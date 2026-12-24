import OMAReductions.R_oeis_a182749_R3

-- Credit: @qtyan0721 with OpenAI Codex (GPT-6).
-- Unconditional prime interval via a shifted Stechkin bound and six real samples.
-- The proof includes the complex digamma estimates, the pairing with multiplicity,
-- a positive cosine polynomial, and a 1,860-cell inequality checked by the kernel.
-- The smoothing and power removal lemmas are adapted from our R3.H1.R1.
-- The analytic foundation before namespace ZM is from @senamakel (PR #2131)
-- as reused in the unconditional part of Mills.mem_Ioo.R1.H2:
-- https://github.com/lefttosolve2/open-math-agents/blob/d50ee96051aa6d969ee2bca6aa437c846e74ff3f/proofs/Mills.mem_Ioo.R1.H2.lean
-- No hypothesis on the zeros and no table of approximate zeros are assumed.

alias Qa:=mul_le_mul_of_nonneg_left
alias Qb:=mul_le_mul_of_nonneg_right
alias Qc:=le_trans
alias Qd:=continuous_const
alias Qe:=Filter.Eventually.of_forall
alias Qf:=lt_of_lt_of_le
alias Qg:=le_of_lt
alias Qh:=le_max_left
alias Qi:=norm_pos_iff
alias Qj:=Nat.cast_nonneg
alias Qk:=mul_nonneg
alias Ql:=Real.log_le_log
alias Qm:=Real.rpow_nonneg
alias Qn:=Real.log_pow
alias Qo:=le_max_right
alias Qp:=div_le_div_of_nonneg_right
alias Qq:=Real.exp_le_exp
alias Qr:=le_add_of_nonneg_right
alias Qs:=Real.log_nonneg
alias Qt:=Finset.sum_le_sum
alias Qu:=Real.log_mul
alias Qv:=Real.rpow_pos_of_pos
alias Qw:=mul_le_mul
alias Qx:=sq_nonneg
alias Qy:=one_div_le_one_div_of_le
alias Qz:=sub_ne_zero
alias Q0:=Complex.abs_im_le_norm
alias Q1:=mul_div_assoc
alias Q2:=lt_of_le_of_lt
alias Q3:=Set.indicator_of_mem
alias Q4:=abs_of_nonneg
alias Q5:=Real.rpow_le_rpow
alias Q6:=div_le_div_of_nonneg_left
alias Q7:=Real.log_le_sub_one_of_pos
alias Q8:=le_of_eq
alias Q9:=Finset.sum_range_succ
alias QA:=Finset.mem_filter
alias QB:=div_nonneg
alias QC:=add_le_add
alias QD:=Summable.of_nonneg_of_le
alias QE:=Real.exp_pos
alias QF:=Function.mem_support
alias QG:=inv_nonneg
alias QH:=ne_of_gt
alias QI:=mul_lt_mul_of_pos_left
alias QJ:=Real.rpow_le_rpow_of_nonpos
alias QK:=tsum_mul_left
alias QL:=mul_ne_zero
alias QM:=Real.mul_rpow
alias QN:=Real.add_one_le_exp
alias QO:=Finset.mul_sum
alias QP:=tendsto_const_nhds
alias QQ:=pow_nonneg
alias QR:=le_add_of_nonneg_left
alias QS:=Set.mem_singleton_iff
alias QT:=Metric.mem_ball
alias QU:=lt_of_not_ge
alias QV:=le_max_of_le_left
alias QW:=Metric.ball_mem_nhds
alias QX:=sub_nonneg
alias QY:=intervalIntegral.integral_const
alias QZ:=two_pos
alias Za:=Real.rpow_le_rpow_of_exponent_le
alias Zb:=tsum_nonneg
alias Zc:=summable_geometric_of_lt_one
alias Zd:=Real.log_two_lt_d9
alias Ze:=Complex.norm_cpow_eq_rpow_re_of_pos
alias Zf:=Real.rpow_add
alias Zg:=summable_nat_add_iff
alias Zh:=pow_ne_zero
alias Zi:=div_le_one
alias Zj:=abs_of_pos
alias Zk:=Nat.zero_le
alias Zl:=Nat.lt_floor_add_one
alias Zm:=Finset.mem_range
alias Zn:=le_total
alias Zo:=Nat.pos_of_ne_zero
alias Zp:=Real.pi_pos
alias Zq:=div_eq_one_iff_eq
alias Zr:=Real.log_div
alias Zs:=Real.exp_log
alias Zt:=MeasureTheory.integral_tsum_of_summable_integral_norm
alias Zu:=Summable.tsum_le_tsum
alias Zv:=Real.sqrt_nonneg
alias Zw:=Finset.sum_congr
alias Zx:=max_eq_left
alias Zy:=Finset.sum_sub_distrib
alias Zz:=Complex.abs_re_le_norm
alias Z0:=Real.rpow_neg
alias Z1:=MeasureTheory.integral_nonneg
alias Z2:=Real.log_le_iff_le_exp
alias Z3:=MeromorphicOn.divisor_apply
alias Z4:=tsum_congr
alias Z5:=mul_one_div_cancel
alias Z6:=abs_nonneg
alias Z7:=Real.log_two_gt_d9
alias Z8:=intervalIntegral.integral_add_adjacent_intervals
alias Z9:=Real.one_sub_inv_le_log_of_pos
alias ZA:=norm_sub_le
alias ZB:=Finset.sum_add_distrib
alias ZC:=Complex.real_smul
alias ZD:=one_div_lt_one_div_of_lt
alias ZE:=Summable.of_norm_bounded
alias ZF:=Real.rpow_one
alias ZG:=Filter.eventually_of_mem
alias ZH:=Complex.continuous_re
alias ZI:=LSeries.term_of_ne_zero
alias ZJ:=min_le_right
alias ZK:=max_eq_right
alias ZL:=le_mul_of_one_le_right
alias ZN:=Set.mem_univ
alias ZO:=Nat.floor_le
alias ZP:=MeromorphicOn.AnalyticOnNhd.divisor_nonneg
alias ZQ:=Filter.Tendsto.congr'
alias ZR:=sub_add_cancel
alias ZS:=min_le_left
alias ZT:=lt_of_le_of_ne
alias ZU:=Summable.sum_le_tsum
alias ZV:=one_pos
alias ZW:=tendsto_nhds_unique
alias ZX:=Metric.mem_nhds_iff
alias ZY:=Complex.exp_ne_zero
alias ZZ:=continuous_id
alias Xa:=Real.rpow_mul
alias Xb:=div_eq_mul_one_div
alias Xc:=abs_le
alias Xd:=Complex.re_le_norm
alias Xe:=Real.rpow_lt_one_of_one_lt_of_neg
alias Xf:=Finset.sum_range_sub'
alias Xg:=pow_two
alias Xh:=differentiable_id
alias Xi:=Summable.tsum_add
alias Xj:=Nat.le_one_iff_eq_zero_or_eq_one
alias Xk:=Nat.cast_pos
alias Xl:=Real.pi_ne_zero
alias Xm:=Real.one_le_rpow
alias Xn:=Real.exp_nat_mul
alias Xo:=MeasureTheory.Integrable.mono'
alias Xp:=two_ne_zero
alias Xq:=norm_add_le
alias Xr:=div_le_self
alias Xs:=Complex.digamma_apply_add_one
alias Xt:=Nat.cast_div_le
alias Xu:=Fintype.card_le_of_injective
alias Xv:=IntervalIntegrable.mono_fun
alias Xw:=Complex.cpow_def_of_ne_zero
alias Xx:=sub_neg_eq_add
alias Xy:=one_le_div
alias Xz:=lt_trans
alias X0:=eq_or_ne
alias X1:=eq_neg_of_add_eq_zero_left
alias X2:=Metric.mem_uniformity_dist
alias X3:=Real.rpow_neg_eq_inv_rpow
alias X4:=Metric.mem_sphere
alias X5:=MeasureTheory.ae_restrict_of_forall_mem
alias X6:=Real.pow_div_factorial_le_exp
alias X7:=Nat.floor_one
alias X8:=Nat.card_eq_fintype_card
alias X9:=Metric.ball_subset_ball
alias XA:=Finset.prod_inv_distrib
alias XB:=sub_pos
alias XC:=norm_tsum_le_tsum_norm
alias XD:=mul_pos
alias XE:=lt_min
alias XF:=le_of_not_gt
alias XG:=Real.sq_sqrt
alias XH:=Real.log_inv
alias XI:=Real.log_exp
alias XJ:=Nat.one_le_iff_ne_zero
alias XK:=Nat.ne_of_gt
alias XL:=mul_le_of_le_one_left
alias XM:=Finset.sum_range_zero
alias XN:=sub_eq_zero
alias XO:=norm_sum_le
alias XP:=mul_eq_zero
alias XQ:=div_ne_zero
alias XR:=differentiable_const
alias XS:=Finset.filter_insert
alias XT:=one_div_mul_one_div
alias XU:=Real.tendsto_harmonic_sub_log
alias XV:=Real.exp_one_gt_d9
alias XW:=Nat.pos_iff_ne_zero
alias XX:=Finset.sum_mul
alias XY:=eventually_ne_nhds
alias XZ:=div_mul_eq_mul_div
alias Wa:=WithTop.coe_lt_coe
alias Wb:=MeasureTheory.integral_sub
alias Wc:=pow_mul
alias Wd:=neg_mul
alias We:=mul_inv
alias Wf:=inv_pos
alias Wg:=Real.log_pos
alias Wh:=Nat.sub_pos_of_lt
alias Wi:=MulChar.one_apply
alias Wj:=neg_le_of_abs_le
alias Wk:=add_le_add_right
alias Wl:=Nat.succ_le_succ
alias Wm:=Nat.floor_eq_iff
alias Wn:=MeasureTheory.ae_of_all
alias Wo:=Finset.mem_image
namespace SmoothedInterval

open MeasureTheory

/-- Finite majorant version of the integrated explicit formula.
The factor 1 / |rho (rho+1)| is bounded by 1 / |Im rho|^2.
The finite set may depend on t, with both signs counted and multiplicity. -/
def H1 : Prop := ∀ t : ℝ, (2:ℝ)^626 ≤ t →
  ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 2 ≤ |z.im|) ∧
    |(∫ u in (0:ℝ)..t, Chebyshev.psi u) - t^2/2| ≤
      4*t + t^2 * ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
        Real.exp (-(1-z.re)*Real.log t - 2*Real.log |z.im|)
/-- A second difference of a primitive bounds the rise of a monotone function. -/
theorem secant_rise (f : ℝ → ℝ) (hf : Monotone f) (x h : ℝ) (hh : 0 ≤ h) :
    (∫ u in (0:ℝ)..(x+2*h), f u) + (∫ u in (0:ℝ)..x, f u) -
      2 * (∫ u in (0:ℝ)..(x+h), f u) ≤ h * (f (x+2*h) - f x) := by
  have left := intervalIntegral.integral_mono_on
    (μ := volume) (f := λ _ ↦ f x) (g := f)
    (show x ≤ x+h by linarith) intervalIntegrable_const hf.intervalIntegrable
    (λ _ ht ↦ hf ht.1)
  have right := intervalIntegral.integral_mono_on
    (μ := volume) (f := f) (g := λ _ ↦ f (x+2*h))
    (show x+h ≤ x+2*h by linarith) hf.intervalIntegrable intervalIntegrable_const
    (λ _ ht ↦ hf ht.2)
  rw [QY, smul_eq_mul] at left right
  have split (a b : ℝ) : (∫ u in (0:ℝ)..a, f u) + (∫ u in a..b, f u) =
      (∫ u in (0:ℝ)..b, f u) :=
    Z8 hf.intervalIntegrable hf.intervalIntegrable
  linarith only [left, right, split x (x+h), split (x+h) (x+2*h)]

theorem start_log {x : ℝ} (hx : (2:ℝ)^626 ≤ x) : 400 ≤ Real.log x := by
  have he := Ql (by positivity) hx
  rw [Qn] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he, Z7]

/-- Explicit slack for removing prime powers. -/
theorem sqrt_budget {x : ℝ} (hx : 0 < x) (hl : 400 ≤ Real.log x) :
    800 * (Real.log x)^2 < Real.sqrt x := by
  have ht := X6 (Real.log x / 2) (by linarith) 5
  rw [Real.exp_half, Zs hx] at ht
  norm_num [Nat.factorial] at ht
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 400) hl 3
  have a4 : (0:ℝ) < (Real.log x)^2 := pow_pos (by linarith) _
  have hh := Qb h3 a4.le
  linarith only [ht, hh, a4]

theorem power_cost {x h : ℝ} (hx : 1 ≤ x) (hl : 400 ≤ Real.log x)
    (hw : x / Real.log x ≤ h) (hy : x + 2*h ≤ 81/80 * x) :
    2 * Real.sqrt (x+2*h) * Real.log (x+2*h) < h / 100 := by
  have a1 : 0 < x := by linarith
  have y5 : 0 < Real.log x := by linarith
  have hh : 0 < h := Qf (by positivity) hw
  have hs := sqrt_budget a1 hl
  have h1 : Real.sqrt (x+2*h) ≤ 2 * Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, XG a1.le]
    linarith
  have h2 : Real.log (x+2*h) ≤ 2 * Real.log x := by
    have ha := Ql (by positivity : 0 < x+2*h) hy
    rw [Qu (by norm_num) a1.ne'] at ha
    linarith only [ha, hl, Q7 (by norm_num : (0:ℝ) < 81/80)]
  have h3 := QI hs (Real.sqrt_pos.mpr a1)
  rw [← sq, XG a1.le] at h3
  calc
    _ ≤ 2 * (2 * Real.sqrt x) * (2 * Real.log x) :=
      Qw         (Qa                        h1 (by norm_num)) h2
        (Qs (by linarith)) (by positivity)
    _ < (x / Real.log x) / 100 := by
      rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ y5]
      linarith only [h3]
    _ ≤ _ := by linarith only [hw]

theorem error_budget {x t d : ℝ} (hx : 0 < x) (hl : 400 ≤ Real.log x)
    (ht : x ≤ t) (rq : t ≤ 81/80*x) :
    (6/25) * (d * (t / Real.log t))^2 ≤ (247/1000) * (d * (x / Real.log x))^2 := by
  have y5 : 0 < Real.log x := by linarith
  have i4 := hx.trans_le ht
  have c5 := Ql hx ht
  have hb : t / Real.log t ≤ 81/80 * (x / Real.log x) := calc
    _ ≤ t / Real.log x := Q6 i4.le y5 c5
    _ ≤ _ := by rw [← Q1]; exact Qp rq y5.le
  have hl1 := y5.trans_le c5
  rw [mul_pow d, mul_pow d, mul_left_comm (6/25 : ℝ), mul_left_comm (247/1000 : ℝ)]
  apply Qa _ (Qx d)
  have hs := pow_le_pow_left₀ (by positivity) hb 2
  linarith only [hs, Qx (x / Real.log x)]

/-- Only the lower bound at the ends and the upper bound at the midpoint
are needed. The assumptions may start at x itself. -/
theorem prime_of_mean {x d : ℝ} (hx : 1 ≤ x) (hl : 400 ≤ Real.log x)
    (hd : 1 ≤ d) (hdu : d ≤ 5/2)
    (lo : ∀ t : ℝ, x ≤ t →
      t^2/2 - (6/25)*(d*(t/Real.log t))^2 ≤ ∫ u in (0:ℝ)..t, Chebyshev.psi u)
    (hi : ∀ t : ℝ, x ≤ t →
      (∫ u in (0:ℝ)..t, Chebyshev.psi u) ≤ t^2/2 + (6/25)*(d*(t/Real.log t))^2) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x * (1 + (2*d) / Real.log x) := by
  let h := d * (x / Real.log x)
  have a1 : 0 < x := by linarith
  have y5 : 0 < Real.log x := by linarith
  have zy : 0 < d := by linarith
  have hh : 0 < h := by unfold h; positivity
  have hw : x / Real.log x ≤ h := le_mul_of_one_le_left (by positivity) hd
  have hy : x + 2*h ≤ 81/80 * x := by
    have hh' : h ≤ x / 160 := by
      unfold h
      rw [← Q1, div_le_div_iff₀ y5 (by norm_num)]
      linarith only [Qb hdu a1.le,
        Qa hl a1.le]
    linarith
  have ha : x ≤ x+h := by linarith
  have hb : x ≤ x+2*h := by linarith
  have er (t : ℝ) (ht : x ≤ t) (rq : t ≤ x+2*h) :
      (6/25)*(d*(t/Real.log t))^2 ≤ (247/1000)*h^2 :=
    error_budget a1 hl ht (rq.trans hy)
  have rise : h / 100 < Chebyshev.psi (x+2*h) - Chebyshev.psi x := by
    apply (mul_lt_mul_iff_right₀ hh).mp
    have sec := secant_rise Chebyshev.psi Chebyshev.psi_mono x h hh.le
    linarith only [sec, lo x le_rfl, lo (x+2*h) hb, hi (x+h) ha,
      er x le_rfl hb, er (x+2*h) hb le_rfl, er (x+h) ha (by linarith), sq_pos_of_pos hh]
  rw [show x * (1 + 2*d / Real.log x) = x + 2*h by unfold h; ring]
  exact A182749.prime_in_interval_of_psi_increase hx hb ((power_cost hx hl hw hy).trans rise)

theorem absorb_linear {x I Z c : ℝ} (hx : 0 < x) (hl : 400 ≤ Real.log x)
    (he : |I - x^2/2| ≤ 4*x + x^2*Z) (hz : (Real.log x)^2 * Z ≤ c) :
    |I - x^2/2| ≤ (c+1/1000)*(x/Real.log x)^2 := by
  have y5 : 0 < Real.log x := by linarith
  have hs := sqrt_budget hx hl
  have hk : 4000 * (Real.log x)^2 ≤ x := by
    have hb : 5 ≤ Real.sqrt x := by nlinarith only [hs, hl]
    have ha := Qb hb (Zv x)
    rw [← sq, XG hx.le] at ha
    linarith only [hs, ha]
  apply he.trans
  rw [div_pow, ← Q1, le_div_iff₀ (by positivity)]
  linarith only [Qa hk hx.le,
    Qa hz (Qx x)]

end SmoothedInterval
theorem Complex.digamma_apply_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (n : ℕ) :
    Complex.digamma (s + n) = Complex.digamma s + ∑ k ∈ Finset.range n, (s + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn (m : ℕ) : s + (n : ℂ) ≠ -(m : ℂ) := λ h ↦
      hs (m + n) (by push_cast at h ⊢; linear_combination h)
    rw [show s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 by push_cast; ring,
      Xs _ hsn, ih, Q9]
    ring
section
namespace Erdos985
end Erdos985
end
section
namespace Erdos985
open ArithmeticFunction Real
end Erdos985
end
section
open scoped BigOperators
namespace Real
lemma vfh {r : ℝ} (hr : 0 ≤ r) (b01 : r ≤ 1 / 2) (m : ℕ) :
    r ^ (m + 1) / (1 - r) ≤ 2 * r ^ (m + 1) := by
  have a7 : 0 ≤ r ^ (m + 1) := QQ hr _
  have tf : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  calc
    r ^ (m + 1) / (1 - r) ≤ r ^ (m + 1) / (1 / 2 : ℝ) := by
      exact Q6 a7 (by positivity) tf
    _ = 2 * r ^ (m + 1) := by ring
end Real
namespace Complex
open scoped BigOperators in
lemma vfT {z : ℂ} (hz : ‖z‖ < 1) :
    -log (1 - z) = ∑' n : ℕ, z ^ (n + 1) / (n + 1) := by
  have h := hasSum_taylorSeries_neg_log hz
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, div_zero, zero_add, Nat.cast_add, Nat.cast_one]
noncomputable
def vap (m : ℕ) (z : ℂ) : ℂ :=
  -logTaylor (m + 1) (-z)
@[simp]
lemma vhg (z : ℂ) : vap 0 z = 0 := by
  simp [vap, logTaylor_succ, logTaylor_zero]
@[simp]
lemma vgl (m : ℕ) : vap m 0 = 0 := by
  simp [vap, logTaylor_at_zero]
lemma vhi (n : ℕ) (z : ℂ) :
    logTaylor (n + 1) (-z) = logTaylor n (-z) - z ^ n / n := by
  rw [logTaylor_succ, Pi.add_apply]
  have wq : (-1 : ℂ) ^ (n + 1) * (-z) ^ n = -z ^ n := by
    have i7 : (-z) ^ n = (((-1 : ℂ) * z) ^ n) := by simp
    rw [i7, mul_pow, ← mul_assoc, ← pow_add]
    have a7 : (-1 : ℂ) ^ (n + 1 + n) = (-1 : ℂ) := by
      rw [show n + 1 + n = 2 * n + 1 by omega, pow_add, Wc]
      norm_num
    rw [a7]
    ring
  rw [show (-1 : ℂ) ^ (n + 1) * (-z) ^ n / n = -(z ^ n / n) by
    rw [wq]
    ring]
  abel
lemma vfy (m : ℕ) (z : ℂ) :
    logTaylor (m + 1) (-z) = -∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  induction m with
  | zero =>
      simp [logTaylor_succ, logTaylor_zero]
  | succ m hm =>
      rw [vhi, hm, Q9]
      have b9 : ((m + 1 : ℕ) : ℂ) = (1 + (m : ℂ)) := by
        simp [Nat.cast_add, Nat.cast_one, add_comm]
      rw [b9]
      ring_nf
lemma vdb (m : ℕ) (z : ℂ) :
    vap m z = ∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  simpa [vap] using congrArg Neg.neg (vfy m z)
lemma vfA (m : ℕ) (z : ℂ) :
    HasDerivAt (vap m) (∑ j ∈ Finset.range m, z ^ j) z := by
  cases m with
  | zero =>
      have i8 : vap 0 = λ _ : ℂ ↦ (0 : ℂ) := by
        funext w
        exact vhg w
      simpa [i8] using (hasDerivAt_const z (c := (0 : ℂ)))
  | succ m =>
      have c3   :
          (∑ j ∈ Finset.range (m + 1), z ^ j) =
            ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (-z) ^ j := by
        refine Zw rfl ?_
        intro j hj
        symm
        calc
          (-1 : ℂ) ^ j * (-z) ^ j = (-1 : ℂ) ^ j * (((-1 : ℂ) * z) ^ j) := by simp
          _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * z ^ j := by rw [mul_pow]; ring
          _ = z ^ j := by
                rw [← pow_add, show j + j = 2 * j by omega, Wc]
                norm_num
      rw [c3]
      simpa [vap] using!
        (((hasDerivAt_logTaylor (m + 1) (-z)).comp z (hasDerivAt_neg z)).neg)
lemma vcP (m : ℕ) :
    Differentiable ℂ (λ z : ℂ ↦ vap m z) := by
  intro z
  exact (vfA m z).differentiableAt
noncomputable
def vaI (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k, z ^ (m + 1 + k) / (m + 1 + k)
lemma vhH {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    Summable (λ k ↦ z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)) := by
  have bu : Summable (λ k : ℕ ↦ ‖z‖ ^ k) :=
    Zc (norm_nonneg z) hz
  refine ZE (g := λ k ↦ ‖z‖ ^ k) bu ?_
  intro k
  rw [norm_div, norm_pow]
  have h1 : (1 : ℝ) ≤ (m + 1 + k : ℝ) := by
    have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
    nlinarith
  have a5 : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (Complex.norm_natCast (m + 1 + k))
  rw [a5]
  calc
    ‖z‖ ^ (m + 1 + k) / (m + 1 + k : ℝ) ≤ ‖z‖ ^ (m + 1 + k) := by
      exact Xr (QQ (norm_nonneg z) _) h1
    _ = ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by rw [pow_add]
    _ ≤ 1 * ‖z‖ ^ k := by
          refine Qb ?_ (QQ (norm_nonneg z) k)
          exact pow_le_one₀ (norm_nonneg z) (Qg hz)
    _ = ‖z‖ ^ k := one_mul _
lemma vhX {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    ‖vaI m z‖ ≤ ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
  dsimp only [vaI]
  have m9 : Summable (λ k ↦ ‖z‖ ^ (m + 1 + k)) := by
    simpa [pow_add] using
      (Zc (norm_nonneg z) hz).mul_left (‖z‖ ^ (m + 1))
  have k8              : Summable (λ k ↦ ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖) := by
    refine QD (λ _ ↦ norm_nonneg _) ?_ m9
    intro k
    rw [norm_div, norm_pow]
    have a5 : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (m + 1 + k))
    rw [a5]
    have hm : 1 ≤ (m + 1 + k : ℝ) := by
      have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
      nlinarith
    exact Xr (QQ (norm_nonneg z) _) hm
  calc
    ‖∑' k, z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖
        ≤ ∑' k, ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖ :=
          XC k8
    _ ≤ ∑' k, ‖z‖ ^ (m + 1 + k) := by
          refine k8.tsum_le_tsum ?_ m9
          intro k
          rw [norm_div, norm_pow]
          have hm : 1 ≤ (m + 1 + k : ℝ) := by
            have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
            nlinarith
          have a5 : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
              (Complex.norm_natCast (m + 1 + k))
          rw [a5]
          exact Xr (QQ (norm_nonneg z) _) hm
    _ = ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
          have mu :
              (λ k ↦ ‖z‖ ^ (m + 1 + k)) = λ k ↦ ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by
            ext k
            rw [pow_add]
          rw [mu, QK]
          have bu := hasSum_geometric_of_lt_one (norm_nonneg z) hz
          rw [bu.tsum_eq, div_eq_mul_inv]
lemma vcn {z : ℂ} (hz : ‖z‖ < 1) (qx : ‖z‖ ≤ 1 / 2) (m : ℕ) :
    ‖vaI m z‖ ≤ 2 * ‖z‖ ^ (m + 1) :=
  (vhX hz m).trans (Real.vfh (norm_nonneg z) qx m)
lemma vcw (m : ℕ) (z : ℂ) :
    ‖vap m z‖ ≤ (m : ℝ) * max 1 (‖z‖ ^ m) := by
  have c3 :
      ‖vap m z‖ ≤ ∑ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖ := by
    rw [vdb]
    exact XO _ _
  have d8    : ∀ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖ ≤ max 1 (‖z‖ ^ m) := by
    intro k hk
    rw [norm_div, norm_pow]
    have tb : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have pf : (1 : ℕ) ≤ k + 1 := Wl (Zk k)
      exact_mod_cast pf
    have tu : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (k + 1))
    have xx : k + 1 ≤ m := Nat.succ_le_iff.2 (Zm.1 hk)
    have ov : ‖z‖ ^ (k + 1) ≤ max 1 (‖z‖ ^ m) := by
      have d0 : 0 ≤ ‖z‖ := norm_nonneg z
      by_cases e9 : ‖z‖ ≤ (1 : ℝ)
      · have : ‖z‖ ^ (k + 1) ≤ 1 := by exact pow_le_one₀ d0 e9
        exact this.trans (Qh _ _)
      · have jm : (1 : ℝ) ≤ ‖z‖ := Qg (QU e9)
        have : ‖z‖ ^ (k + 1) ≤ ‖z‖ ^ m := pow_le_pow_right₀ jm xx
        exact this.trans (Qo _ _)
    calc
      ‖z‖ ^ (k + 1) / ‖((k : ℂ) + 1)‖ = ‖z‖ ^ (k + 1) / ((k : ℝ) + 1) := by simp [tu]
      _ ≤ ‖z‖ ^ (k + 1) := by
            exact Xr (QQ (norm_nonneg z) _) tb
      _ ≤ max 1 (‖z‖ ^ m) := ov
  have c8      :
      (∑ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖) ≤
        ∑ _k ∈ Finset.range m, max 1 (‖z‖ ^ m) :=
    Qt (λ k hk ↦ d8 k hk)
  have g6 : ∑ _k ∈ Finset.range m, max 1 (‖z‖ ^ m) = (m : ℝ) * max 1 (‖z‖ ^ m) := by
    simp [Finset.sum_const]
  exact c3.trans (c8.trans_eq g6)
lemma vcC {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    -log (1 - z) = vap m z + vaI m z := by
  let f : ℕ → ℂ := λ k ↦ z ^ (k + 1) / ((k : ℂ) + 1)
  have fm : Summable f := by
    simpa [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (vhH hz 0)
  have mv := fm.sum_add_tsum_nat_add m
  rw [vfT hz, vdb, ← mv]
  congr 1
  dsimp only [vaI]
  refine Z4 λ k ↦ ?_
  simp only [f, Nat.cast_add]
  ring_nf
end Complex
end
section
noncomputable section
namespace Complex
variable {z : ℂ}
theorem vgp (z : ℂ) : -‖z‖ ≤ z.re :=
  Wj (Zz z)
lemma vee (u : ℂ) (n : ℕ) (hu : (1 : ℝ) ≤ ‖u‖) :
    ‖(u ^ n)⁻¹‖ ≤ 1 := by
  have bj : (1 : ℝ) ≤ ‖u ^ n‖ := by
    rw [Complex.norm_pow]
    exact one_le_pow₀ hu
  calc ‖(u ^ n)⁻¹‖ = ‖(1 : ℂ) / u ^ n‖ := by rw [inv_eq_one_div]
    _ = 1 / ‖u ^ n‖ := by
        have sj : ‖(1 : ℂ)‖ = (1 : ℝ) := by simpa using Complex.norm_natCast 1
        rw [Complex.norm_div, sj]
    _ ≤ 1 := by simpa [one_div] using inv_le_one_of_one_le₀ bj
end Complex
end
end
section
noncomputable section
open scoped BigOperators
open Set
namespace Complex
def vae (m : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (vap m z)
lemma vep (m : ℕ) (z : ℂ) :
    vae m z = (1 - z) * exp (vap m z) := by
  simp [vae]
@[simp]
lemma viJ (m : ℕ) : vae m 0 = 1 := by
  simp [vae, vgl]
lemma vbb (m : ℕ) (z : ℂ) :
    vae m z = 0 ↔ z = 1 := by
  constructor
  · intro hz
    rw [vae] at hz
    rcases XP.mp hz with h1 | h2
    · exact (XN.mp h1).symm
    · exact absurd h2 (exp_ne_zero _)
  · rintro rfl
    simp [vae]
lemma vcH (m : ℕ) (z : ℂ) :
    vae m z ≠ 0 ↔ z ≠ 1 := by
  simpa [ne_eq] using (not_congr (vbb (m := m) (z := z)))
lemma vdV (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    vae m z ≠ 0 :=
  (vcH (m := m) (z := z)).2 hz
lemma vaB (m : ℕ) :
    Differentiable ℂ (λ z : ℂ ↦ vae m z) := by
  simpa [vae] using!
    ((XR (c := (1 : ℂ))).sub differentiable_id).mul
      (differentiable_exp.comp (vcP m))
theorem vcR (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    analyticOrderAt (λ z : ℂ ↦ vae m (z / a)) a = (1 : ℕ∞) := by
  set F : ℂ → ℂ := λ z ↦ vae m (z / a)
  have hF : AnalyticAt ℂ F a := by
    have a2 : Differentiable ℂ (λ z : ℂ ↦ z / a) := by
      simp [div_eq_mul_inv]
    have d5 : Differentiable ℂ F := (vaB m).comp a2
    exact Differentiable.analyticAt (f := F) d5 a
  let g : ℂ → ℂ := λ z ↦ (-a⁻¹) * Complex.exp (vap m (z / a))
  have hg : AnalyticAt ℂ g a := by
    have a2 : Differentiable ℂ (λ z : ℂ ↦ z / a) := by
      simp [div_eq_mul_inv]
    have kl : Differentiable ℂ (λ z : ℂ ↦ vap m (z / a)) :=
      (vcP m).comp a2
    have s8 : Differentiable ℂ (λ z : ℂ ↦ Complex.exp (vap m (z / a))) :=
      (Complex.differentiable_exp).comp kl
    have ts : Differentiable ℂ g := by
      simpa [g] using s8.const_mul (-a⁻¹ : ℂ)
    exact Differentiable.analyticAt (f := g) ts a
  have r7 : g a ≠ 0 := by
    have c1 : (-a⁻¹ : ℂ) ≠ 0 := by simp [ha]
    have ym : Complex.exp (vap m (a / a)) ≠ 0 :=
      ZY (vap m (a / a))
    simpa [g] using QL c1 ym
  refine (hF.analyticOrderAt_eq_natCast (n := 1)).2 ?_
  refine ⟨g, hg, r7, ?_⟩
  refine Qe ?_
  intro z
  have a36 : (1 - z / a) = (z - a) * (-a⁻¹) := by
    have h1 : (1 : ℂ) = a * a⁻¹ := by simp [ha]
    simp [div_eq_mul_inv, h1]
    ring
  simp only [F, g, pow_one, smul_eq_mul]
  rw [vep]
  simp [a36, mul_assoc]
lemma vci (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (e9 : z ≠ 1) :
    vae m z = exp (-vaI m z) := by
  unfold vae
  have od : 1 - z ≠ 0 := Qz.mpr e9.symm
  rw [← exp_log od, ← Complex.exp_add]
  have c3   : log (1 - z) + vap m z = -vaI m z := by
    have x9 := vcC hz m
    calc
      log (1 - z) + vap m z
          = log (1 - z) + (vap m z + vaI m z) - vaI m z := by ring
      _ = log (1 - z) + (-log (1 - z)) - vaI m z := by rw [x9]
      _ = -vaI m z := by ring
  simp [c3]
theorem vbf {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖vae m z - 1‖ ≤ 4 * ‖z‖ ^ (m + 1) := by
  by_cases hm : m = 0
  · subst hm
    have d9 : ‖(1 - z) - 1‖ ≤ 4 * ‖z‖ ^ 1 := by
      have h : (1 - z) - 1 = -z := by ring
      calc
        ‖(1 - z) - 1‖ = ‖-z‖ := by simp [h]
        _ = ‖z‖ := norm_neg z
        _ = ‖z‖ ^ 1 := by simp
        _ ≤ 4 * ‖z‖ ^ 1 := by nlinarith [QQ (norm_nonneg z) 1]
    simpa [vae] using d9
  · have t9    : ‖z‖ < 1 := Q2 hz (by norm_num)
    by_cases e9 : z = 1
    · exfalso; rw [e9] at hz; norm_num at hz
    have mu : vae m z = exp (-vaI m z) :=
      vci m t9 e9
    rw [mu]
    have br := vcn t9 hz m
    have gb        : ‖-vaI m z‖ ≤ 1 := by
      simp only [norm_neg]
      have : ‖vaI m z‖ ≤ 1 := by
        have st : 0 < m := Zo hm
        have h2 : 2 ≤ m + 1 := by
          exact Wl (Nat.succ_le_iff.2 st)
        have a7 : (‖z‖ ^ (m + 1)) ≤ (‖z‖ ^ 2) := by
          have jm : ‖z‖ ≤ 1 := by nlinarith [hz]
          have a10 : 0 ≤ ‖z‖ := norm_nonneg z
          exact pow_le_pow_of_le_one a10 jm h2
        have a0 : 2 * ‖z‖ ^ (m + 1) ≤ 2 * ‖z‖ ^ 2 := by gcongr
        have cx : 2 * ‖z‖ ^ 2 ≤ 1 := by
          have d0 : 0 ≤ ‖z‖ := norm_nonneg z
          have b67 : ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ d0 hz 2
          nlinarith
        exact (br.trans a0).trans cx
      linarith
    have n9 : ‖exp (-vaI m z) - 1‖ ≤ 2 * ‖-vaI m z‖ :=
      Complex.norm_exp_sub_one_le gb
    simp only [norm_neg] at n9
    calc
      ‖exp (-vaI m z) - 1‖ ≤ 2 * ‖vaI m z‖ := n9
      _ ≤ 2 * (2 * ‖z‖ ^ (m + 1)) := by gcongr
      _ = 4 * ‖z‖ ^ (m + 1) := by ring
lemma vcc (m : ℕ) (z : ℂ) :
    Real.log ‖1 - z‖ - ‖vap m z‖ ≤ Real.log ‖vae m z‖ := by
  by_cases e9 : z = (1 : ℂ)
  · subst e9
    simp [vae]
  set S : ℂ := vap m z
  have hS : vae m z = (1 - z) * Complex.exp S := by
    simp [vae, S]
  have o8 : 0 < ‖(1 : ℂ) - z‖ :=
    Qi.mpr (Qz.mpr (Ne.symm e9))
  have b2   :
      Real.log ‖vae m z‖ = Real.log ‖1 - z‖ + S.re := by
    have f1 : ‖(1 : ℂ) - z‖ ≠ 0 := QH o8
    calc
      Real.log ‖vae m z‖
          = Real.log (‖(1 : ℂ) - z‖ * ‖Complex.exp S‖) := by
              simp [hS]
      _ = Real.log ‖(1 : ℂ) - z‖ + Real.log ‖Complex.exp S‖ := by
            simpa using (Qu f1 (QH (by simp)))
      _ = Real.log ‖(1 : ℂ) - z‖ + S.re := by
            simp [Complex.norm_exp, XI]
      _ = Real.log ‖1 - z‖ + S.re := by simp [sub_eq_add_neg, add_comm]
  have f3 : S.re ≥ -‖S‖ := Complex.vgp S
  have : Real.log ‖vae m z‖ ≥ Real.log ‖1 - z‖ - ‖S‖ := by
    linarith [b2, f3]
  simpa [S] using this
lemma vcT {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ (1 / 2 : ℝ)) :
    (-2 : ℝ) * ‖z‖ ^ (m + 1) ≤ Real.log ‖vae m z‖ := by
  have t9 : ‖z‖ < (1 : ℝ) := Q2 hz (by norm_num)
  have e9 : z ≠ (1 : ℂ) := by
    intro h
    have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by
      simpa [h] using hz
    norm_num at this
  have b7 : vae m z = Complex.exp (-vaI m z) :=
    vci m t9 e9
  have b2 :
      Real.log ‖vae m z‖ = (-vaI m z).re := by
    simp [b7, Complex.norm_exp, XI]
  have f3 : (-vaI m z).re ≥ -‖vaI m z‖ := by
    simpa [norm_neg] using Complex.vgp (-vaI m z)
  have dv := vcn t9 hz m
  have : (-vaI m z).re ≥ (-2 : ℝ) * ‖z‖ ^ (m + 1) := by
    calc
      (-vaI m z).re ≥ -‖vaI m z‖ := f3
      _ ≥ (-2 : ℝ) * ‖z‖ ^ (m + 1) := by
            nlinarith [dv]
  simpa [b2, mul_assoc, mul_left_comm, mul_comm] using this
end Complex
end
end
section
noncomputable section
open Filter Topology
namespace Complex
theorem vbY {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (λ w : ℂ ↦ vae 1 (w / a)) z =
      1 / (z - a) + 1 / a := by
  have hE :
      (λ   w : ℂ ↦  vae 1 (w / a)) =
        λ w : ℂ ↦ (1 - w / a) * exp (w / a) := by
    ext w
    simp [vep, vdb]
  have hf : (1 - z / a) ≠ 0 := by
    intro i8
    have a2 : z / a = 1 := by
      exact (XN.mp i8).symm
    exact hz ((Zq ha).1 a2)
  rw [hE,
    logDeriv_mul z hf (exp_ne_zero (z / a)) (by fun_prop) (by fun_prop)]
  have ex : logDeriv (λ w : ℂ ↦ 1 - w / a) z = 1 / (z - a) := by
    rw [logDeriv_apply]
    have j6 : deriv (λ w : ℂ ↦ 1 - w / a) z = -(1 / a) := by
      simp [one_div]
    rw [j6]
    have haz : -z + a ≠ 0 := by
      simpa [sub_eq_add_neg, add_comm] using Qz.mpr (Ne.symm hz)
    field_simp [ha, Qz.mpr hz, haz]
    have a60 : a - z ≠ 0 := Qz.mpr (Ne.symm hz)
    have hza : z - a = -(a - z) := by ring
    rw [hza]
    field_simp [a60]
  have ao     : logDeriv (λ w : ℂ ↦ exp (w / a)) z = 1 / a := by
    rw [logDeriv_apply]
    have j6 : deriv (λ w : ℂ ↦ exp (w / a)) z =
        exp (z / a) * (1 / a) := by
      simp [one_div]
    rw [j6]
    field_simp [exp_ne_zero (z / a)]
  rw [ex, ao]
end Complex
end
end
section
open Filter Topology Set
namespace MeromorphicOn
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U K : Set 𝕜} {z : 𝕜}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
lemma vdH (f : 𝕜 → E) {U K : Set 𝕜}
    (hK : IsCompact K) (vd : K ⊆ U) :
    (K ∩ (MeromorphicOn.divisor f U).support).Finite := by
  classical
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have h7 :
      ∀ x ∈ K, ∃ V : Set 𝕜, V ∈ 𝓝 x ∧ Set.Finite (V ∩ D.support) := by
    intro x hxK
    rcases D.supportLocallyFiniteWithinDomain x (vd hxK) with ⟨V, hV, h8⟩
    exact ⟨V, hV, h8⟩
  choose V uv zb using h7
  rcases hK.elim_nhds_subcover' (U := λ x hx ↦ V x hx) (hU := λ x hx ↦ uv x hx) with
    ⟨t, ht⟩
  have d2 :
      K ∩ D.support ⊆ ⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support) := by
    intro y hy
    rcases hy with ⟨hyK, hyS⟩
    have we : y ∈ ⋃ x ∈ t, V (x : 𝕜) x.2 := ht hyK
    rcases Set.mem_iUnion.1 we with ⟨x, rg⟩
    rcases Set.mem_iUnion.1 rg with ⟨hxT, hyV⟩
    refine Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ?_⟩
    exact ⟨hxT, ⟨hyV, hyS⟩⟩
  have yg : Set.Finite (⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support)) := by
    classical
    refine (t.finite_toSet).biUnion ?_
    intro x hx
    simpa using (zb (x : 𝕜) x.2)
  exact yg.subset d2
end MeromorphicOn
end
section
open Set
namespace Complex.Hadamard
def vhE (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor f U z))
abbrev vab (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  {p : vhE f U // p.1 ≠ 0}
abbrev vaa {f : ℂ → ℂ} {U : Set ℂ} (p : vab f U) : ℂ :=
  p.1.1
@[simp]
lemma vao {f : ℂ → ℂ} {U : Set ℂ} (p : vab f U) :
    vaa p ≠ 0 := p.2
@[simp]
lemma vbm {f : ℂ → ℂ} {U : Set ℂ}
    (p : vab f U) :
    MeromorphicOn.divisor f U (vaa p) ≠ 0 := by
  have hn :
      Int.toNat (MeromorphicOn.divisor f U (vaa p)) ≠ 0 := by
    intro h0
    have q0 : Fin 0 := by
      simpa [vaa, h0] using p.1.2
    exact Fin.elim0 q0
  intro a2
  have : Int.toNat (MeromorphicOn.divisor f U (vaa p)) = 0 := by
    simp [a2]
  exact hn this
noncomputable def vac (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : ℂ :=
  ∏' p : vab f U, vae m (z / vaa p)
@[simp]
lemma vaC (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) :
    vac m f U 0 = 1 := by
  simp [vac]
end Complex.Hadamard
end
section
namespace Complex
section UniformMul
theorem _root_.TendstoUniformlyOn.vhF {ι : Type*} {p : Filter ι} {K : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {h : ℂ → ℂ}
    (hF : TendstoUniformlyOn F f p K) (hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C) :
    TendstoUniformlyOn (λ n z ↦ h z * F n z) (λ z ↦ h z * f z) p K := by
  intro u hu
  rcases X2.1 hu with ⟨ε, vw, hεu⟩
  rcases hh with ⟨C, hC⟩
  set C' : ℝ := max C 1
  have cg : 0 < C' := Qf (by norm_num : (0 : ℝ) < 1) (Qo _ _)
  have w0 : ∀ z ∈ K, ‖h z‖ ≤ C' := λ z hz ↦ Qc (hC z hz) (Qh _ _)
  have hv : {p : ℂ × ℂ | dist p.1 p.2 < ε / C'} ∈ uniformity ℂ :=
    X2.2 ⟨ε / C', div_pos vw cg, λ _ _ n8 ↦ n8⟩
  have vl : ∀ᶠ n in p, ∀ z : ℂ, z ∈ K → dist (f z) (F n z) < ε / C' := hF _ hv
  filter_upwards [vl] with n hn z j9
  have r6 : ‖f z - F n z‖ < ε / C' := by simpa [dist_eq_norm] using hn z j9
  have a3 : ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ :=
    Qb (w0 z j9) (norm_nonneg _)
  have c5 : C' * ‖f z - F n z‖ < C' * (ε / C') := QI r6 cg
  have a5 :
      ‖h z * f z - h z * F n z‖ = ‖h z‖ * ‖f z - F n z‖ := by
    calc
      ‖h z * f z - h z * F n z‖ = ‖h z * (f z - F n z)‖ := by simp [mul_sub]
      _ = ‖h z‖ * ‖f z - F n z‖ := by simp
  have yq    : dist (h z * f z) (h z * F n z) < ε := by
    rw [dist_eq_norm, a5]
    have a35 : ‖h z‖ * ‖f z - F n z‖ < ε := by
      calc
        ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ := a3
        _ < C' * (ε / C') := c5
        _ = ε := by field_simp [cg.ne']
    exact a35
  exact hεu yq
end UniformMul
end Complex
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
lemma vaT {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (vp : Metric.closedBall (0 : ℂ) B ⊆ U) :
    Finite {p : vab f U // ‖vaa p‖ ≤ B} := by
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hK : IsCompact (Metric.closedBall (0 : ℂ) B) := isCompact_closedBall _ _
  have wv : ((Metric.closedBall (0 : ℂ) B) ∩ D.support).Finite :=
    MeromorphicOn.vdH (f := f) (U := U)
      (K := Metric.closedBall (0 : ℂ) B) hK vp
  set pts : Set ℂ := ((Metric.closedBall (0 : ℂ) B) ∩ D.support) \ {0}
  have a27 : pts.Finite := wv.sdiff
  let : Fintype pts := a27.fintype
  let T : Type := Σ z : pts, Fin (Int.toNat (D z.1))
  have : Finite T := by infer_instance
  let F :
      {p : vab f U // ‖vaa p‖ ≤ B} → T := λ p ↦
    ⟨⟨vaa p.1, by
        have i9 : vaa p.1 ∈ Metric.closedBall (0 : ℂ) B := by
          simpa [Metric.mem_closedBall, dist_zero_right] using p.2
        have jw       : vaa p.1 ∈ D.support := by
          have gv        :
              Int.toNat (MeromorphicOn.divisor f U (vaa p.1)) ≠ 0 := by
            intro h0
            have xc :
                Fin (Int.toNat (MeromorphicOn.divisor f U (vaa p.1))) := by
              simpa [D] using p.1.1.2
            have : Fin 0 := by simpa [h0] using xc
            exact Fin.elim0 this
          have b70 : D (vaa p.1) ≠ 0 := by
            intro dm
            apply gv
            simp [D, dm]
          simp [D, Function.locallyFinsuppWithin.support, Function.support]
        have kw : vaa p.1 ≠ 0 := vao p.1
        exact ⟨⟨i9, jw⟩, by simp [QS]⟩⟩,
      p.1.1.2⟩
  refine Finite.of_injective F ?_
  intro p q gr
  apply Subtype.ext
  apply Subtype.ext
  have h' := (Sigma.mk.inj_iff.1 gr)
  have hz : vaa p.1 = vaa q.1 := congrArg Subtype.val h'.1
  apply (Sigma.mk.inj_iff).2
  refine ⟨hz, ?_⟩
  exact h'.2
lemma vat {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (vp : Metric.closedBall (0 : ℂ) B ⊆ U) :
    ({p : vab f U | ‖vaa p‖ ≤ B} : Set _).Finite := by
  let s : Set (vab f U) := {p | ‖vaa p‖ ≤ B}
  have : Finite (↥s) :=
    vaT (f := f) (U := U) B vp
  exact Set.toFinite s
lemma vbu {z a : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : ‖z‖ ≤ R) (ha : (2 * R : ℝ) < ‖a‖) :
    ‖z / a‖ ≤ (1 / 2 : ℝ) := by
  have n0 : 0 < (2 * R : ℝ) := by nlinarith [hR]
  have c0 : ‖a‖⁻¹ < (2 * R)⁻¹ := by
    simpa [one_div] using ZD n0 ha
  have m5 : ‖z‖ * ‖a‖⁻¹ ≤ R * ‖a‖⁻¹ :=
    Qb hz (QG.2 (norm_nonneg a))
  have m4 : R * ‖a‖⁻¹ < R * (2 * R)⁻¹ :=
    QI c0 hR
  have p9 : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
    have bw : (R : ℝ) ≠ 0 := hR.ne'
    rw [show R * (2 * R)⁻¹ = R / (2 * R) by simp [div_eq_mul_inv]]
    field_simp [bw]
  have a5 : ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := by
    simp [div_eq_mul_inv]
  exact Qg <| by
    calc
      ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := a5
      _ ≤ R * ‖a‖⁻¹ := m5
      _ < R * (2 * R)⁻¹ := m4
      _ = (1 / 2 : ℝ) := p9
theorem vaM
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : vab f (Set.univ : Set ℂ), z ≠ vaa p) :
    Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      1 / (z - vaa p) + 1 / vaa p) := by
  let R : ℝ := max ‖z‖ 1
  have hRpos : 0 < R := Qf (by norm_num : (0 : ℝ) < 1) (Qo _ _)
  have n1 : ‖z‖ ≤ R := Qh _ _
  let u : vab f (Set.univ : Set ℂ) → ℝ :=
    λ p ↦ (2 * R) * (‖vaa p‖⁻¹ ^ (2 : ℕ))
  have hu : Summable u := h_sum.mul_left (2 * R)
  refine hu.of_norm_bounded_eventually ?_
  have n4    :
      ∀ᶠ p : vab f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖vaa p‖ := by
    have h8   :
        ({p : vab f (Set.univ : Set ℂ) | ‖vaa p‖ ≤
          2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact vat
        (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := h8.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖vaa p‖ ≤ 2 * R := by simpa using hp
    exact QU this
  filter_upwards [n4] with p hp
  let a : ℂ := vaa p
  have f4 : a ≠ 0 := vao p
  have qz : z - a ≠ 0 := Qz.mpr (hz p)
  have d8 : 1 / (z - a) + 1 / a = z / (a * (z - a)) := by
    field_simp [f4, qz]
    ring
  have jt : ‖a‖ ≤ ‖z‖ + ‖z - a‖ := by
    have a24 : ‖a‖ ≤ ‖z‖ + ‖a - z‖ := by
      have h := Xq z (a - z)
      simpa [a, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
    simpa [norm_sub_rev] using a24
  have fv : ‖a‖ / 2 ≤ ‖z - a‖ := by
    nlinarith [jt, n1, hp]
  have a5    : ‖1 / (z - a) + 1 / a‖ ≤ (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by
    rw [d8, norm_div, norm_mul]
    have r9 : 0 < ‖a‖ := Qi.mpr f4
    have ai : 0 < ‖z - a‖ := Qi.mpr qz
    rw [div_eq_mul_inv]
    calc
      ‖z‖ * (‖a‖ * ‖z - a‖)⁻¹
          = ‖z‖ * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              field_simp [r9.ne', ai.ne']
      _ ≤ R * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              gcongr
      _ ≤ R * ‖a‖⁻¹ * (2 * ‖a‖⁻¹) := by
              gcongr
              have ic : 0 < ‖a‖ / 2 := by positivity
              have c0 : ‖z - a‖⁻¹ ≤ (‖a‖ / 2)⁻¹ := by
                simpa [one_div] using Qy ic fv
              have ie : (‖a‖ / 2)⁻¹ = 2 * ‖a‖⁻¹ := by field_simp [r9.ne']
              simpa [ie] using c0
      _ = (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by ring
  simpa [u, a] using a5
theorem vcq
    (m : ℕ) (f : ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn
      (λ   (p : vab f (Set.univ : Set ℂ)) (z : ℂ) ↦
        vae m (z / vaa p))
      (vac m f (Set.univ : Set ℂ)) K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, s0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := Qf (by norm_num : (0 : ℝ) < 1) (Qo _ _)
  have ay : ∀ z ∈ K, ‖z‖ ≤ R := λ z j9 ↦ Qc (s0 z j9) (Qh _ _)
  let g : vab f (Set.univ : Set ℂ) → ℂ → ℂ :=
    λ p z ↦ vae m (z / vaa p) - 1
  let u : vab f (Set.univ : Set ℂ) → ℝ :=
    λ p ↦ (4 * R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have n4    :
      ∀ᶠ p : vab f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖vaa p‖ := by
    have h8   :
        ({p : vab f (Set.univ : Set ℂ) | ‖vaa p‖ ≤ 2 * R} :
            Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact vat (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := h8.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖vaa p‖ ≤ 2 * R := by simpa using hp
    exact QU this
  have q3     :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [n4] with p hp z j9
    have n1 : ‖z‖ ≤ R := ay z j9
    have o3 : ‖z / vaa p‖ ≤ (1 / 2 : ℝ) := by
      exact vbu hRpos n1 hp
    have hE :
        ‖vae m (z / vaa p) - 1‖ ≤
          4 * ‖z / vaa p‖ ^ (m + 1) :=
      vbf (m := m) (z := z / vaa p) o3
    have m1     :
        ‖z / vaa p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1)) := by
      have : ‖z / vaa p‖ = ‖z‖ * ‖vaa p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z‖ * ‖vaa p‖⁻¹) ^ (m + 1) =
          ‖z‖ ^ (m + 1) * (‖vaa p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have ah : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z) n1 (m + 1)
      gcongr
    dsimp [g, u]
    nlinarith [hE, m1]
  have ml : ∀ p, ContinuousOn (g p) K := by
    intro p
    have bm : Continuous (λ z : ℂ ↦ vae m z) :=
      (vaB m).continuous
    have a2 : Continuous λ z : ℂ ↦ z / vaa p := by
      simpa [div_eq_mul_inv] using! (ZZ.mul Qd)
    have b4 : Continuous λ z : ℂ ↦ vae m (z / vaa p) :=
      bm.comp a2
    simpa only [g] using b4.continuousOn.fun_sub Qd.continuousOn
  have d3 :
      HasProdUniformlyOn (λ p z ↦ 1 + g p z) (λ z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu q3 ml
  simpa [g, vac, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    using! d3
theorem vav
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (λ   (p : vab f (Set.univ : Set ℂ)) (z : ℂ) ↦
        vae m (z / vaa p))
      (vac m f (Set.univ : Set ℂ))
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := λ p z ↦ vae m (z / vaa p))
      (g := vac m f (Set.univ : Set ℂ))
      (s := (Set.univ : Set ℂ)) isOpen_univ ?_
  intro K vd hK
  simpa using
    (vcq (m := m) (f := f) (K := K) hK h_sum)
theorem vau
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (vac m f (Set.univ : Set ℂ)) (Set.univ : Set ℂ) := by
  have h7   :
      TendstoLocallyUniformlyOn
        (λ   (s : Finset (vab f (Set.univ : Set ℂ))) (z : ℂ) ↦
          ∏ p ∈ s, vae m (z / vaa p))
        (vac m f (Set.univ : Set ℂ))
        Filter.atTop (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn] using
      (vav (m := m) (f := f) h_sum)
  have hF :
      ∀ᶠ s : Finset (vab f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ
          (λ z : ℂ ↦ ∏ p ∈ s, vae m (z / vaa p))
          (Set.univ : Set ℂ) := by
    refine Qe ?_
    intro s
    have d5    :
        Differentiable ℂ
          (λ z : ℂ ↦ ∏ p ∈ s, vae m (z / vaa p)) := by
      let F : vab f (Set.univ : Set ℂ) → ℂ → ℂ :=
        λ p z ↦ vae m (z / vaa p)
      have vl  : ∀ p ∈ s, Differentiable ℂ (F p) := by
        intro p hp
        have a2   : Differentiable ℂ (λ z : ℂ ↦ z / vaa p) := by
          have : Differentiable ℂ (λ z : ℂ ↦ z * ((vaa p)⁻¹)) :=
            (differentiable_id : Differentiable ℂ (λ z : ℂ ↦ z)).mul_const
              ((vaa p)⁻¹)
          simp [div_eq_mul_inv]
        exact (vaB m).comp a2
      simpa [F] using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := F) (u := s) vl)
    simpa using d5.differentiableOn
  have : (Filter.atTop : Filter (Finset (vab f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact h7.differentiableOn hF isOpen_univ
theorem vcz
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    DifferentiableAt ℂ (vac m f (Set.univ : Set ℂ)) z :=
  ((vau m f h_sum) z (by simp)).differentiableAt
    (by simp)
theorem vcB
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : vab f (Set.univ : Set ℂ), z ≠ vaa p)
    (kg : vac 1 f (Set.univ : Set ℂ) z ≠ 0) :
    logDeriv (vac 1 f (Set.univ : Set ℂ)) z =
      ∑' p : vab f (Set.univ : Set ℂ),
        (1 / (z - vaa p) + 1 / vaa p) := by
  let Φ : vab f (Set.univ : Set ℂ) → ℂ → ℂ :=
    λ p w ↦ vae 1 (w / vaa p)
  have hf : ∀ p, Φ p z ≠ 0 := by
    intro p
    have i5 : vaa p ≠ 0 := vao p
    refine vdV 1 ?_
    intro h
    exact hz p ((Zq i5).1 h)
  have hd : ∀ p, DifferentiableOn ℂ (Φ p) (Set.univ : Set ℂ) := by
    intro p
    have a2   : Differentiable ℂ (λ w : ℂ ↦ w / vaa p) := by
      have : Differentiable ℂ (λ w : ℂ ↦ w * ((vaa p)⁻¹)) :=
        (differentiable_id : Differentiable ℂ (λ w : ℂ ↦ w)).mul_const
          ((vaa p)⁻¹)
      simp [div_eq_mul_inv]
    exact ((vaB 1).comp a2).differentiableOn
  have bf  : Summable λ p ↦ logDeriv (Φ p) z := by
    have hm :
        Summable (λ p : vab f (Set.univ : Set ℂ) ↦
          1 / (z - vaa p) + 1 / vaa p) :=
      vaM h_sum hz
    refine hm.congr ?_
    intro p
    have i5 : vaa p ≠ 0 := vao p
    simpa [Φ] using
      (Complex.vbY
        (a := vaa p) (z := z) i5 (hz p)).symm
  have du : MultipliableLocallyUniformlyOn Φ (Set.univ : Set ℂ) := by
    have d3 := vav
      (m := 1) (f := f) h_sum
    simpa [Φ, vac] using d3.multipliableLocallyUniformlyOn
  have a30 : (∏' p, Φ p z) ≠ 0 := by
    simpa [Φ, vac] using kg
  have b2 : logDeriv (∏' p, Φ p ·) z = ∑' p, logDeriv (Φ p) z :=
    logDeriv_tprod_eq_tsum (s := (Set.univ : Set ℂ)) isOpen_univ (by simp)
      hf hd bf du a30
  calc
    logDeriv (vac 1 f (Set.univ : Set ℂ)) z
        = ∑' p, logDeriv (Φ p) z := by
          simpa [Φ, vac] using! b2
    _ = ∑' p : vab f (Set.univ : Set ℂ),
          (1 / (z - vaa p) + 1 / vaa p) := by
          refine Z4 λ p ↦ ?_
          have i5 : vaa p ≠ 0 := vao p
          simpa [Φ] using
            Complex.vbY
              (a := vaa p) (z := z) i5 (hz p)
end Complex.Hadamard
end
section
open Set
namespace Complex.Hadamard
end Complex.Hadamard
end
section
noncomputable section
open Set
open scoped Topology BigOperators
namespace Complex.Hadamard
lemma vaw {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    MeromorphicOn.divisor f (Set.univ : Set ℂ) z = (analyticOrderNatAt f z : ℤ) := by
  have eo : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro w hw
    exact (Differentiable.analyticAt (f := f) hf w).meromorphicAt
  simp only
    [Z3 eo (by simp : z ∈ (Set.univ : Set ℂ)), analyticOrderNatAt]
  have m8 : AnalyticAt ℂ f z := Differentiable.analyticAt (f := f) hf z
  cases h : analyticOrderAt f z with
  | top =>
      simp [m8.meromorphicOrderAt_eq, h]
  | coe n =>
      simp [m8.meromorphicOrderAt_eq, h]
theorem vcl (f : ℂ → ℂ) (z₀ : ℂ) :
    ({p : vab f (Set.univ : Set ℂ) | vaa p = z₀} :
      Set _).Finite := by
  have d2   :
      ({p : vab f (Set.univ : Set ℂ) | vaa p = z₀} : Set _)
        ⊆ ({p : vab f (Set.univ : Set ℂ) | ‖vaa p‖ ≤ ‖z₀‖} :
          Set _) := by
    intro p hp
    have : vaa p = z₀ := hp
    simp [this]
  have h8   :
      ({p : vab f (Set.univ : Set ℂ) | ‖vaa p‖ ≤ ‖z₀‖} :
        Set _).Finite := by
    have : Metric.closedBall (0 : ℂ) ‖z₀‖ ⊆ (Set.univ : Set ℂ) := by simp
    simpa using (vat (f := f) (U := (Set.univ : Set ℂ))
      (B := ‖z₀‖) this)
  exact h8.subset d2
def vad (f : ℂ → ℂ) (z₀ : ℂ) :
    Finset (vab f (Set.univ : Set ℂ)) :=
  (vcl (f := f) z₀).toFinset
@[simp]
lemma vai (f : ℂ → ℂ) (z₀ : ℂ)
    (p : vab f (Set.univ : Set ℂ)) :
    p ∈ vad (f := f) z₀ ↔ vaa p = z₀ := by
  simp [vad]
theorem vdS
    (f : ℂ → ℂ) (z₀ : ℂ) :
    ∀ᶠ s : Finset (vab f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      vad (f := f) z₀ ⊆ s := by
  refine (Filter.eventually_atTop.2 ?_)
  refine ⟨vad (f := f) z₀, ?_⟩
  intro s hs
  exact hs
lemma vbP (f : ℂ → ℂ) {z₀ : ℂ} (fu : z₀ ≠ 0) :
    (vad (f := f) z₀).card =
      Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) := by
  let S : Set (vab f (Set.univ : Set ℂ)) := {p | vaa p = z₀}
  have hS : S.Finite := vcl (f := f) z₀
  set n : ℕ := Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀)
  have g6    : Nat.card S = n := by
    classical
    have : Fintype S := hS.fintype
    let e : S ≃ Fin n :=
      { toFun := by
          intro x
          rcases x with ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have jl : z = z₀ := by simpa [vaa] using! hp
          subst jl
          simpa [n] using q
        invFun := by
          intro q
          refine ⟨⟨⟨z₀, ?_⟩, fu⟩, ?_⟩
          · simpa [n] using q
          · simp [S, vaa]
        left_inv := by
          rintro ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have jl : z = z₀ := by simpa [vaa] using! hp
          subst jl
          (ext; rfl)
        right_inv := by
          intro q
          rfl }
    have h := Nat.card_congr (α := S) (β := Fin n) e
    simpa using (h.trans (by simp))
  have qd : S.ncard = n := by
    simpa [Nat.card_coe_set_eq] using g6
  have hto : hS.toFinset = vad (f := f) z₀ := by
    rfl
  have gg : S.ncard = (vad (f := f) z₀).card := by
    have h' : S.ncard = hS.toFinset.card := Set.ncard_eq_toFinset_card S hS
    simpa [hto] using h'
  exact gg.symm.trans qd
lemma vaA
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (fu : z₀ ≠ 0) :
    (vad (f := f) z₀).card = analyticOrderNatAt f z₀ := by
  have a2 :
      MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀ = (analyticOrderNatAt f z₀ : ℤ) :=
    vaw (f := f) hf z₀
  have rs : Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) =
    analyticOrderNatAt f z₀ := by
    simp [a2]
  exact (vbP (f := f) (z₀ := z₀) fu).trans rs
lemma vcf
    {f : ℂ → ℂ} (z₀ : ℂ) (p : vab f (Set.univ : Set ℂ)) :
    p ∉ vad (f := f) z₀ ↔ vaa p ≠ z₀ := by
  simp [vai]
end Complex.Hadamard
end
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
noncomputable def vam
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : vab f (Set.univ : Set ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if p ∈ vad (f := f) z₀ then (1 : ℂ)
    else vae m (z / vaa p)
@[simp]
theorem vbF
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : vab f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∈ vad (f := f) z₀) :
    vam m f z₀ p z = 1 := by
  classical
  simp [vam, hp]
@[simp]
theorem vaV
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : vab f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∉ vad (f := f) z₀) :
    vam m f z₀ p z =
      vae m (z / vaa p) := by
  classical
  simp [vam, hp]
lemma vfa
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : vab f (Set.univ : Set ℂ)) (z : ℂ) :
    vam m f z₀ p z =
      if vaa p = z₀ then (1 : ℂ)
      else vae m (z / vaa p) := by
  classical
  by_cases h : vaa p = z₀
  · have hp : p ∈ vad (f := f) z₀ := by
      simpa [vai] using h
    simp [vbF, hp, h]
  · have hp : p ∉ vad (f := f) z₀ := by
      intro bb
      exact h ((vai f z₀ p).1 bb)
    simp [vaV, hp, h]
noncomputable def vag (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, vae m (z / vaa p)
theorem vax (m : ℕ) {f : ℂ → ℂ}
    (p : vab f (Set.univ : Set ℂ)) :
    Differentiable ℂ (λ z : ℂ ↦ vae m (z / vaa p)) := by
  have a2 : Differentiable ℂ (λ z : ℂ ↦ z / vaa p) := by
    simp [div_eq_mul_inv]
  exact (vaB m).comp a2
theorem vbM (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ))) :
    Differentiable ℂ (vag m f s) := by
  let Φ : vab f (Set.univ : Set ℂ) → ℂ → ℂ :=
    λ p z ↦ vae m (z / vaa p)
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    exact vax m p
  simpa [vag, Φ] using!
    (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)
theorem vbo (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    AnalyticAt ℂ (vag m f s) z₀ :=
  (vbM m f s).analyticAt z₀
noncomputable def vah
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, vam m f z₀ p z
@[simp]
lemma vdQ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ))) (z : ℂ) :
    vah m f z₀ s z =
      ∏ p ∈ s, if vaa p = z₀ then (1 : ℂ)
        else vae m (z / vaa p) := by
  simp [vah, vam,
    vai]
theorem vct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ))) :
    Differentiable ℂ (vah m f z₀ s) := by
  let Φ : vab f (Set.univ : Set ℂ) → ℂ → ℂ :=
    λ p z ↦ vam m f z₀ p z
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    by_cases y3 : p ∈ vad (f := f) z₀
    · have qu : Φ p = λ _ ↦ (1 : ℂ) := by
        ext z
        simp only [Φ, vbF m f z₀ p z y3]
      rw [qu]
      exact XR (1 : ℂ)
    · have qu : Φ p = λ z ↦ vae m (z / vaa p) := by
        ext z
        simp only [Φ, vaV m f z₀ p z y3]
      rw [qu]
      exact vax m p
  have b7 : (λ z : ℂ ↦ ∏ p ∈ s, Φ p z) =
      vah m f z₀ s := by
    ext z
    simp [Φ, vah]
  have : Differentiable ℂ (λ z : ℂ ↦ ∏ p ∈ s, Φ p z) := by
    simpa using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)
  simpa [b7] using this
noncomputable def vaf
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (z : ℂ) : ℂ :=
  ∏' p : vab f (Set.univ : Set ℂ), vam m f z₀ p z
theorem vbz
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn (λ (p : vab f (Set.univ : Set ℂ)) (z : ℂ) ↦
        vam m f z₀ p z) (vaf m f z₀)
      K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, s0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := Qf (by norm_num : (0 : ℝ) < 1) (Qo _ _)
  have ay : ∀ z ∈ K, ‖z‖ ≤ R := λ z j9 ↦ Qc (s0 z j9) (Qh _ _)
  let term : vab f (Set.univ : Set ℂ) → ℂ → ℂ := λ p z ↦
    vam m f z₀ p z
  let g : vab f (Set.univ : Set ℂ) → ℂ → ℂ := λ p z ↦ term p z - 1
  let u : vab f (Set.univ : Set ℂ) → ℝ :=
    λ p ↦ (4 * R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have n4    :
      ∀ᶠ p : vab f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖vaa p‖ := by
    have h8   :
        ({p : vab f (Set.univ : Set ℂ) | ‖vaa p‖ ≤ 2 * R} :
          Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact vat (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := h8.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖vaa p‖ ≤ 2 * R := by simpa using hp
    exact QU this
  have q3     :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [n4] with p hp z j9
    by_cases y3 : p ∈ vad (f := f) z₀
    · have j1 : vaa p = z₀ :=
        (vai (f := f) (z₀ := z₀) p).1 y3
      have i2 : 0 ≤ u p := by
        dsimp [u]
        refine Qk ?_ ?_
        · nlinarith [QQ (show 0 ≤ R from Qg hRpos) (m + 1)]
        · exact QQ (QG.2 (norm_nonneg _)) (m + 1)
      simp [g, term, vam, j1, i2, sub_eq_add_neg]
    · have n1   : ‖z‖ ≤ R := ay     z j9
      have o3     : ‖z / vaa p‖ ≤ (1 / 2 : ℝ) := by
        have n0 : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
        have c0 : ‖vaa p‖⁻¹ < (2 * R)⁻¹ := by
          simpa [one_div] using (ZD n0 hp)
        have m5 : ‖z‖ * ‖vaa p‖⁻¹ ≤ R * ‖vaa p‖⁻¹ := by
          refine Qb n1 ?_
          exact QG.2 (norm_nonneg _)
        have m4 : R * ‖vaa p‖⁻¹ < R * (2 * R)⁻¹ :=
          QI c0 hRpos
        have c5 : ‖z‖ * ‖vaa p‖⁻¹ < R * (2 * R)⁻¹ :=
          Q2 m5 m4
        have p9 : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
          have bw : (R : ℝ) ≠ 0 := hRpos.ne'
          have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
          rw [this]
          field_simp [bw]
        have a5 : ‖z / vaa p‖ = ‖z‖ * ‖vaa p‖⁻¹ := by
          simp [div_eq_mul_inv]
        have jk : ‖z / vaa p‖ < (1 / 2 : ℝ) := by
          calc
            ‖z / vaa p‖ = ‖z‖ * ‖vaa p‖⁻¹ := a5
            _ < R * (2 * R)⁻¹ := c5
            _ = (1 / 2 : ℝ) := p9
        exact Qg jk
      have hE : ‖vae m (z / vaa p) - 1‖ ≤
            4 * ‖z / vaa p‖ ^ (m + 1) :=
        vbf (m := m) (z := z / vaa p) o3
      have m1     : ‖z / vaa p‖ ^ (m + 1) ≤
            (R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1)) := by
        have : ‖z / vaa p‖ = ‖z‖ * ‖vaa p‖⁻¹ := by
          simp [div_eq_mul_inv]
        rw [this]
        have : (‖z‖ * ‖vaa p‖⁻¹) ^ (m + 1) =
            ‖z‖ ^ (m + 1) * (‖vaa p‖⁻¹ ^ (m + 1)) := by
          simp [mul_pow]
        rw [this]
        have ah : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
          pow_le_pow_left₀ (norm_nonneg z) n1 (m + 1)
        gcongr
      dsimp [g, term, u]
      simp [vam, y3] at *
      nlinarith [hE, m1]
  have ml   : ∀ p, ContinuousOn (g p) K := by
    intro p
    by_cases y3 : p ∈ vad (f := f) z₀
    · have j1 : vaa p = z₀ :=
        (vai (f := f) (z₀ := z₀) p).1 y3
      simpa [g, term, vam, j1, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm] using
        (continuousOn_const : ContinuousOn (λ _ : ℂ ↦ (0 : ℂ)) K)
    · have rm : vaa p ≠ z₀ :=
        (vcf (f := f) z₀ p).1 y3
      have bm : Continuous (λ z : ℂ ↦ vae m z) :=
        (vaB m).continuous
      have a2 : Continuous λ z : ℂ ↦ z / vaa p := by
        simpa [div_eq_mul_inv] using! (ZZ.mul Qd)
      have b4 : Continuous λ z : ℂ ↦ vae m (z / vaa p) :=
        bm.comp a2
      have : ContinuousOn (λ z : ℂ ↦ vae m (z / vaa p) - 1) K :=
        (b4.continuousOn.sub Qd.continuousOn)
      simpa [g, term, vam, vai, rm] using this
  have d3 :
      HasProdUniformlyOn (λ p z ↦ 1 + g p z) (λ z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu q3 ml
  have d8 :
      HasProdUniformlyOn (λ p z ↦ term p z) (λ z ↦ ∏' p, term p z) K := by
    simpa [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using d3
  refine d8.congr_right ?_
  intro z hz
  simp [term, vaf, vam]
theorem vbq
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (λ   (p : vab f (Set.univ : Set ℂ)) (z : ℂ) ↦
        vam m f z₀ p z)
      (vaf m f z₀)
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := λ p z ↦ vam m f z₀ p z)
      (g := vaf m f z₀) (s := (Set.univ : Set ℂ))
      isOpen_univ ?_
  intro K vd hK
  simpa using
    (vbz (m := m) (f := f) (z₀ := z₀)
      (K := K) hK h_sum)
theorem vaK
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (λ   s : Finset (vab f (Set.univ : Set ℂ)) ↦
        vah m f z₀ s)
      (vaf m f z₀)
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have d3    :
      HasProdLocallyUniformlyOn
        (λ   (p : vab f (Set.univ : Set ℂ)) (z : ℂ) ↦
          vam m f z₀ p z)
        (vaf m f z₀)
        (Set.univ : Set ℂ) :=
    vbq (m := m) (f := f)
      (z₀ := z₀) h_sum
  have h :
      TendstoLocallyUniformlyOn
        (λ   (s : Finset (vab f (Set.univ : Set ℂ))) (z : ℂ) ↦
          ∏ p ∈ s,
            if vaa p = z₀ then (1 : ℂ)
            else vae m (z / vaa p))
        (vaf m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn, vam, vai]
      using d3
  refine h.congr (G := λ s z ↦ vah m f z₀ s z) ?_
  intro s z hz
  simp [vdQ]
theorem vaW
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (vaf m f z₀) (Set.univ : Set ℂ) := by
  have h7   :
      TendstoLocallyUniformlyOn
        (λ   s : Finset (vab f (Set.univ : Set ℂ)) ↦
          vah m f z₀ s)
        (vaf m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    vaK (m := m) (f := f)
      (z₀ := z₀) h_sum
  have hF :
      ∀ᶠ s : Finset (vab f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ (vah m f z₀ s) (Set.univ : Set ℂ) := by
    refine Qe ?_
    intro s
    exact (vct m f z₀ s).differentiableOn
  have : (Filter.atTop : Filter (Finset (vab f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact h7.differentiableOn hF isOpen_univ
lemma vbH
    (m : ℕ) (f : ℂ → ℂ) (z₀ z : ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ)))
    (hs : vad (f := f) z₀ ⊆ s) :
    vag m f s z =
      vag m f (vad (f := f) z₀) z *
        vah m f z₀ s z := by
  classical
  let fiber : Finset (vab f (Set.univ : Set ℂ)) :=
    vad (f := f) z₀
  let P : vab f (Set.univ : Set ℂ) → Prop := λ p ↦ p ∈ fiber
  let term : vab f (Set.univ : Set ℂ) → ℂ :=
    λ p ↦ vae m (z / vaa p)
  have de : s.filter P = fiber := by
    ext p
    constructor
    · intro hp
      exact (QA.mp hp).2
    · intro hp
      exact QA.mpr ⟨hs hp, hp⟩
  have d6 :
      (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) = ∏ p ∈ s, term p := by
    simpa [term] using
      (Finset.prod_filter_mul_prod_filter_not (s := s) (p := P) (f := term))
  have hP : (∏ p ∈ s with P p, term p) = vag m f fiber z := by
    have hg : ∀ x ∈ s \ fiber, (if x ∈ fiber then term x else (1 : ℂ)) = 1 := by
      intro x hx
      have wg : x ∉ fiber := (Finset.mem_sdiff.mp hx).2
      simp [wg]
    have hfg :
        ∀ x ∈ fiber, term x = (if x ∈ fiber then term x else (1 : ℂ)) := by
      intro x hx
      simp [hx]
    have d2 := (Finset.prod_subset_one_on_sdiff (s₁ := fiber) (s₂ := s)
        (f := term) (g := λ x ↦ if x ∈ fiber then term x else (1 : ℂ)) hs hg hfg)
    simpa [vag, term, P, fiber, Finset.prod_filter] using d2.symm
  have xh : (∏ p ∈ s with ¬ P p, term p) = vah m f z₀ s z := by
    simp [vah, vam, term, P, fiber,
      Finset.prod_filter, vai]
  have om : ∏ p ∈ s, term p = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) :=
    d6.symm
  calc
    vag m f s z
        = ∏ p ∈ s, term p := by simp [vag, term]
    _ = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) := om
    _ = vag m f fiber z * vah m f z₀ s z := by
      simp [hP, xh, fiber]
end Complex.Hadamard
end
section
noncomputable section
open Complex Filter Function Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem vbl
    (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    analyticOrderAt (λ z : ℂ ↦ ∏ p ∈ s, vae m (z / vaa p))
        z₀ = ((s.filter (λ p ↦ vaa p = z₀)).card : ℕ∞) := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [analyticOrderAt_eq_zero]
  · intro p s hp hs
    by_cases b7 : vaa p = z₀
    · have i5  : vaa p ≠ 0 := p.property
      have q6 :
          AnalyticAt ℂ (λ z : ℂ ↦ vae m (z / vaa p)) z₀ := by
        exact (vax m p).analyticAt z₀
      have t5 : AnalyticAt ℂ (λ z : ℂ ↦ ∏ q ∈ s, vae m
          (z / vaa q)) z₀ := by
        simpa [vag] using! vbo m f s z₀
      let fac : ℂ → ℂ := λ z : ℂ ↦ vae m (z / vaa p)
      let rest : ℂ → ℂ := λ z : ℂ ↦ ∏ q ∈ s, vae m (z / vaa q)
      have a0   :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) q6 t5)
      have g6    :
          (Finset.filter (λ q ↦ vaa q = z₀) (insert p s)).card =
            (Finset.filter (λ q ↦ vaa q = z₀) s).card + 1 := by
        simp [b7, hp, XS]
      have f2 : analyticOrderAt fac z₀ = (1 : ℕ∞) := by
        simpa [fac, b7] using
          (vcR (m := m) (a := vaa p) i5)
      have ws : analyticOrderAt rest z₀ = ((s.filter
          (λ q ↦ vaa q = z₀)).card : ℕ∞) := by
        simpa [rest] using hs
      have p1     :
          (λ   z : ℂ ↦  ∏ q ∈ insert p s, vae m (z / vaa q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Qe ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (λ z : ℂ ↦ ∏ q ∈ insert p s, vae m
            (z / vaa q)) z₀ = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr p1)
        _ = analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := a0
        _ = (1 : ℕ∞) + ((s.filter (λ q ↦ vaa q = z₀)).card : ℕ∞) := by
              simp [f2, ws]
        _ = (((insert p s).filter (λ q ↦ vaa q = z₀)).card : ℕ∞) := by
              simp [g6, Nat.add_comm]
    · have q6      :
          AnalyticAt ℂ (λ z : ℂ ↦ vae m (z / vaa p)) z₀ := by
        exact (vax m p).analyticAt z₀
      have yi    : analyticOrderAt (λ z : ℂ ↦ vae m
          (z / vaa p)) z₀ = 0 := by
        have i5 : vaa p ≠ 0 := p.property
        have j1   : vae m (z₀ / vaa p) ≠ 0 := by
          have : (z₀ / vaa p) ≠ 1 := by
            intro h1
            have : z₀ = vaa p := by
              have : z₀ = (z₀ / vaa p) * (vaa p) := by
                simp [div_eq_mul_inv]
              simpa [h1, div_eq_mul_inv, i5] using this
            exact b7 (this.symm)
          exact (vcH m (z₀ / vaa p)).2 this
        simpa using (q6.analyticOrderAt_eq_zero).2 (by simpa using j1)
      have g6    :
          (Finset.filter (λ q ↦ vaa q = z₀) (insert p s)).card =
            (Finset.filter (λ q ↦ vaa q = z₀) s).card := by
        simp [b7, XS]
      have t5 : AnalyticAt ℂ (λ z : ℂ ↦ ∏ q ∈ s, vae m
          (z / vaa q)) z₀ := by
        simpa [vag] using! vbo m f s z₀
      let fac : ℂ → ℂ := λ z : ℂ ↦ vae m (z / vaa p)
      let rest : ℂ → ℂ := λ z : ℂ ↦ ∏ q ∈ s, vae m (z / vaa q)
      have a0   :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) q6 t5)
      have p1     :
          (λ   z : ℂ ↦  ∏ q ∈ insert p s, vae m (z / vaa q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Qe ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (λ z : ℂ ↦ ∏ q ∈ insert p s, vae m
        (z / vaa q)) z₀
            = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr p1)
        _ = analyticOrderAt rest z₀ := by
              calc
                analyticOrderAt (fac * rest) z₀ = analyticOrderAt fac z₀ +
                    analyticOrderAt rest z₀ := a0
                _ = analyticOrderAt rest z₀ := by
                      have tp : analyticOrderAt fac z₀ = 0 := by
                        simpa [fac] using yi
                      simp [tp]
        _ = ((s.filter (λ q ↦ vaa q = z₀)).card : ℕ∞) := by
              simpa [rest] using hs
        _ = (((insert p s).filter (λ q ↦ vaa q = z₀)).card : ℕ∞) := by
              simpa using congrArg (λ n : ℕ ↦ (n : ℕ∞)) g6.symm
theorem vbO
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ)))
    (hs : vad (f := f) z₀ ⊆ s) :
    analyticOrderAt
        (λ z : ℂ ↦ ∏ p ∈ s, vae m (z / vaa p))
        z₀ = ((vad (f := f) z₀).card : ℕ∞) := by
  have h :=
    vbl
      (m := m) (f := f) (s := s) (z₀ := z₀)
  have de      :
      s.filter (λ p ↦ vaa p = z₀) =
        vad (f := f) z₀ := by
    ext p
    constructor
    · intro gu
      have nt : vaa p = z₀ := (QA.mp gu).2
      simpa [vai] using nt
    · intro ko
      have nt : vaa p = z₀ :=
        (vai (f := f) (z₀ := z₀) p).1 ko
      have se : p ∈ s := hs (by simpa [vai] using nt)
      exact QA.2 ⟨se, nt⟩
  simpa [de] using h
theorem vbt
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (vab f (Set.univ : Set ℂ)))
    (hs : vad (f := f) z₀ ⊆ s) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
        (λ   z : ℂ ↦  ∏ p ∈ s, vae m (z / vaa p))
          =ᶠ[𝓝 z₀]
          λ z : ℂ ↦ (z - z₀) ^ (vad (f := f) z₀).card • g z := by
  let F : ℂ → ℂ := λ z : ℂ ↦ ∏ p ∈ s, vae m (z / vaa p)
  have vk : AnalyticAt ℂ F z₀ := by
    simpa [F, vag] using! vbo m f s z₀
  have va     :
      analyticOrderAt F z₀ =
        ((vad (f := f) z₀).card : ℕ∞) := by
    simpa [F] using
      (vbO (m := m)
      (f := f) (z₀ := z₀) (s := s) hs)
  refine (vk.analyticOrderAt_eq_natCast (n := (vad
    (f := f) z₀).card)).1 ?_
  simp [va]
end Complex.Hadamard
end
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem vbU
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (λ s : Finset (vab f (Set.univ : Set ℂ)) ↦ vag m f s)
      (vac m f (Set.univ : Set ℂ))
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have d3    :
      HasProdLocallyUniformlyOn
        (λ   (p : vab f (Set.univ : Set ℂ)) (z : ℂ) ↦
          vae m (z / vaa p))
        (vac m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    vav (m := m) (f := f) h_sum
  simpa [HasProdLocallyUniformlyOn, vag] using! d3
theorem vbS
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) {K : Set ℂ} (hK : IsCompact K) (vc : ∀ z ∈ K, z ≠ z₀) :
    TendstoUniformlyOn
      (λ s z ↦ (vag m f s z) / (z - z₀) ^ k)
      (λ z ↦ (vac m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (vab f (Set.univ : Set ℂ))))
      K := by
  have h7   :
      TendstoLocallyUniformlyOn
        (λ s : Finset (vab f (Set.univ : Set ℂ)) ↦ vag m f s)
        (vac m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (vbU (m := m) (f := f) h_sum).mono
      (by intro z hz; simp)
  have wj    :
      TendstoUniformlyOn
        (λ s : Finset (vab f (Set.univ : Set ℂ)) ↦ vag m f s)
        (vac m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 h7
  let h : ℂ → ℂ := λ z ↦ ((z - z₀) ^ k)⁻¹
  have hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C := by
    have b4 : ContinuousOn h K := by
      have a7 : ContinuousOn (λ z : ℂ ↦ (z - z₀) ^ k) K := by
        fun_prop
      refine a7.inv₀ ?_
      intro z hz
      have d0 : z - z₀ ≠ 0 := Qz.mpr (vc z hz)
      exact Zh k d0
    have zj : IsCompact (h '' K) := hK.image_of_continuousOn b4
    rcases (isBounded_iff_forall_norm_le.1 zj.isBounded) with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro z hz
    exact hC (h z) ⟨z, hz, rfl⟩
  have ro     :=
    (TendstoUniformlyOn.vhF (p := (Filter.atTop : Filter (Finset (vab f
    (Set.univ : Set ℂ)))))
        (K := K)
        (F := λ s z ↦ vag m f s z)
        (f := λ z ↦ vac m f (Set.univ : Set ℂ) z)
        (h := h)
        wj hh)
  simpa [h, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ro
theorem vaN
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (λ s z ↦ (vag m f s z) / (z - z₀) ^ k)
      (λ z ↦ (vac m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (vab f (Set.univ : Set ℂ))))
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have u7 : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have ka : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z
      simp
    simp [ka]
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact u7).2 ?_
  intro K zi hK
  have vc : ∀ z ∈ K, z ≠ z₀ := by
    intro z j9
    have : z ∈ (Set.univ : Set ℂ) \ {z₀} := zi j9
    exact by simpa [Set.mem_sdiff, QS] using this.2
  exact vbS
    (m := m) (f := f) h_sum (z₀ := z₀) (k := k) (hK := hK) vc
open Filter
theorem vba
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ ε > 0, ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧
      u z₀ ≠ 0 ∧
        ∀ z : ℂ, z ∈ Metric.ball z₀ ε → z ≠ z₀ →
          (vac m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (vad (f := f) z₀).card =
            (vaf m f z₀ z) * u z := by
  let fiber : Finset (vab f (Set.univ : Set ℂ)) :=
    vad (f := f) z₀
  have mh   : ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧
          (λ   z : ℂ ↦  vag m f fiber z) =ᶠ[𝓝 z₀]
            λ z : ℂ ↦ (z - z₀) ^ fiber.card • u z := by
    simpa [fiber, vag] using
      (vbt (m := m) (f := f) (z₀ := z₀)
        (s := fiber) (by rfl : fiber ⊆ fiber))
  rcases mh with ⟨u, gc, i2, a13⟩
  have bb : {z : ℂ | vag m f fiber z =
      (z - z₀) ^ fiber.card • u z} ∈ 𝓝 z₀ := a13
  rcases ZX.1 bb with ⟨ε, hε, i9⟩
  refine ⟨ε, hε, u, gc, i2, ?_⟩
  have hq :
      TendstoLocallyUniformlyOn (λ s z ↦ (vag m f s z) / (z - z₀) ^ fiber.card)
        (λ z ↦ (vac m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter (Finset (vab f (Set.univ : Set ℂ))))
        ((Set.univ : Set ℂ) \ {z₀}) :=
    vaN
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) (k := fiber.card)
  have yw    :
      TendstoLocallyUniformlyOn
        (λ   s : Finset (vab f (Set.univ : Set ℂ)) ↦
          vah m f z₀ s)
        (vaf m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    vaK (m := m) (f := f)
    (z₀ := z₀) h_sum
  intro z hz w2
  have m2 : z ∈ ((Set.univ : Set ℂ) \ {z₀}) := by
    refine ⟨by simp, ?_⟩
    simpa [QS] using w2
  have hF : Tendsto (λ s : Finset (vab f (Set.univ : Set ℂ)) ↦
          (vag m f s z) / (z - z₀) ^ fiber.card) (Filter.atTop : Filter _)
        (𝓝 ((vac m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)) :=
    hq.tendsto_at m2
  have vh  : Tendsto  (λ s : Finset (vab f (Set.univ : Set ℂ)) ↦
          vah m f z₀ s z) (Filter.atTop : Filter _)
        (𝓝 (vaf m f z₀ z)) :=
    yw.tendsto_at (by simp : z ∈ (Set.univ : Set ℂ))
  have hG : Tendsto (λ s : Finset (vab f (Set.univ : Set ℂ)) ↦
          (vah m f z₀ s z) * u z) (Filter.atTop : Filter _)
        (𝓝 ((vaf m f z₀ z) * u z)) :=
    (vh.mul QP)
  have d2 : ∀ᶠ s : Finset (vab f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      fiber ⊆ s := vdS (f := f) z₀
  have x6             :
      ∀ᶠ s : Finset (vab f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
        (vag m f s z) / (z - z₀) ^ fiber.card
          = (vah m f z₀ s z) * u z := by
    filter_upwards [d2] with s hs
    have d6     :
        vag m f s z =
          vag m f fiber z * vah m f z₀ s z := by
      simpa [fiber] using
        (vbH (m := m) (f := f) (z₀ := z₀)
          (z := z) (s := s) hs)
    have yh :
        vag m f fiber z = (z - z₀) ^ fiber.card • u z := by
      exact i9 hz
    have i7 : (z - z₀) ^ fiber.card ≠ 0 :=
      Zh _ (Qz.mpr w2)
    set a : ℂ := (z - z₀) ^ fiber.card
    have ha : a ≠ 0 := by simpa [a] using i7
    set c : ℂ := vah m f z₀ s z with hc
    rw [d6, yh, smul_eq_mul]
    calc
      ((a * u z) * c) / a
          = (a * (u z * c)) / a := by simp [mul_assoc]
      _ = u z * c := by
            simpa [mul_assoc] using (mul_div_cancel_left₀ (u z * c) ha)
      _ = c * u z := by ac_rfl
      _ = (vah m f z₀ s z) * u z := by
            simp [c]
  have vi  :
      Tendsto
        (λ   s : Finset (vab f (Set.univ : Set ℂ)) ↦
          (vag m f s z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter _)
        (𝓝 ((vaf m f z₀ z) * u z)) := by
    have a53  :
        ∀ᶠ s : Finset (vab f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
          (vah m f z₀ s z) * u z
            = (vag m f s z) / (z - z₀) ^ fiber.card := by
      filter_upwards [x6] with s hs
      exact hs.symm
    exact (hG.congr' a53)
  exact ZW hF vi
theorem vbw
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, BddAbove (norm ∘ (λ z : ℂ ↦
      (vac m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (vad (f := f) z₀).card) ''
      ((Metric.ball z₀ r) \ {z₀})) := by
  rcases vba (m := m) (f := f) (h_sum := h_sum)
    (z₀ := z₀) with ⟨ε, hε, u, gc, i2, b7⟩
  have huC : ContinuousAt u z₀ := gc.continuousAt
  have kh : {z : ℂ | ‖u z - u z₀‖ < 1} ∈ 𝓝 z₀ := by
    have : u ⁻¹' Metric.ball (u z₀) (1 : ℝ) ∈ 𝓝 z₀ :=
      huC.preimage_mem_nhds (QW (u z₀) (by norm_num))
    simpa [Metric.ball, dist_eq_norm, Set.preimage] using this
  rcases ZX.1 kh with ⟨r0, a6, sd⟩
  set r : ℝ := min (ε / 2) r0
  have hrpos : 0 < r := XE (by nlinarith [hε]) a6
  have or : r < ε := Q2 (ZS _ _) (by nlinarith [hε])
  have oi      : ∀ z ∈ Metric.ball z₀ r, ‖u z‖ ≤ ‖u z₀‖ + 1 := by
    intro z hz
    have d0 : z ∈ Metric.ball z₀ r0 := by
      have : r ≤ r0 := ZJ _ _
      exact X9 this hz
    have d5 : ‖u z - u z₀‖ < 1 := sd d0
    have jt : ‖u z‖ ≤ ‖u z - u z₀‖ + ‖u z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using
        (Xq (u z - u z₀) (u z₀))
    have : ‖u z‖ ≤ 1 + ‖u z₀‖ := Qc jt (by nlinarith [Qg d5])
    nlinarith [this]
  have tt :
      DifferentiableOn ℂ (vaf m f z₀) (Set.univ : Set ℂ) :=
    vaW (m := m) (f := f) (z₀ := z₀) h_sum
  have ud : ContinuousOn (vaf m f z₀) (Metric.closedBall z₀ r) :=
    (tt.continuousOn).mono (by intro z hz; simp)
  have hK : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall _ _
  rcases (isBounded_iff_forall_norm_le.1 (hK.image_of_continuousOn ud).isBounded) with ⟨C, hC⟩
  refine ⟨r, hrpos, ⟨C * (‖u z₀‖ + 1), ?_⟩⟩
  rintro _ ⟨z, vz, rfl⟩
  rcases vz with ⟨qw, w2⟩
  have oe : z ∈ Metric.ball z₀ ε := X9 or.le qw
  have wd : z ≠ z₀ := by simpa [QS] using w2
  have hq :
      (vac m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (vad (f := f) z₀).card
        = vaf m f z₀ z * u z :=
    b7 z oe wd
  have hCz : ‖vaf m f z₀ z‖ ≤ C := by
    have j9 : z ∈ Metric.closedBall z₀ r := Metric.mem_closedBall.2 (Qg qw)
    exact hC _ ⟨z, j9, rfl⟩
  have huZ : ‖u z‖ ≤ ‖u z₀‖ + 1 := oi z qw
  have nf : 0 ≤ C := Qc (norm_nonneg _) hCz
  have a0   : ‖vaf m f z₀ z * u z‖ ≤ C * (‖u z₀‖ + 1) := by
    calc
      ‖vaf m f z₀ z * u z‖
          = ‖vaf m f z₀ z‖ * ‖u z‖ := by simp
      _ ≤ C * (‖u z₀‖ + 1) := by
            exact Qw hCz huZ (norm_nonneg _) nf
  simpa [Function.comp, hq] using a0
theorem vcG
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    vaf m f z₀ z₀ ≠ 0 := by
  let Φ : vab f (Set.univ : Set ℂ) → ℂ :=
    λ   p ↦  if vaa p = z₀ then (1 : ℂ)
      else vae m (z₀ / vaa p)
  let a : vab f (Set.univ : Set ℂ) → ℂ := λ p ↦ Φ p - 1
  have vx    : ∀ p, Φ p ≠ 0 := by
    intro p
    by_cases hp : vaa p = z₀
    · simp [Φ, hp]
    · have j1 : vaa p ≠ z₀ := hp
      have hz : z₀ / vaa p ≠ (1 : ℂ) := by
        intro h
        by_cases i5 : vaa p = 0
        · have : z₀ / vaa p = (0 : ℂ) := by simp [i5]
          have dn := h
          rw [this] at dn
          exact (show False from (by simpa using (show (0 : ℂ) ≠ (1 : ℂ) from by simp) dn))
        · have : z₀ = vaa p := (Zq i5).1 h
          exact j1 this.symm
      have hE : vae m (z₀ / vaa p) ≠ 0 := by
        intro h0
        have : z₀ / vaa p = (1 : ℂ) :=
          (vbb (m := m) (z := z₀ / vaa p)).1 h0
        exact hz this
      simp [Φ, hp, hE]
  have ga : ‖z₀‖ ≤ max ‖z₀‖ 1 := Qh _ _
  set R : ℝ := max ‖z₀‖ 1
  have hRpos : 0 < R := Qf (by norm_num : (0 : ℝ) < 1) (Qo _ _)
  let u : vab f (Set.univ : Set ℂ) → ℝ :=
    λ p ↦ (4 * R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have n4    :
      ∀ᶠ p : vab f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖vaa p‖ := by
    have h8 : ({p : vab f (Set.univ : Set ℂ) | ‖vaa p‖ ≤
        2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact vat (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := h8.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖vaa p‖ ≤ 2 * R := by simpa using hp
    exact QU this
  have q3     :
      ∀ᶠ p in Filter.cofinite, ‖a p‖ ≤ u p := by
    filter_upwards [n4] with p hp
    have p6 : 0 < ‖vaa p‖ := Xz (by nlinarith [hRpos]) hp
    have o3     : ‖z₀ / vaa p‖ ≤ (1 / 2 : ℝ) := by
      have n0 : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
      have c0 : ‖vaa p‖⁻¹ < (2 * R)⁻¹ := by
        simpa [one_div] using (ZD n0 hp)
      have m5 : ‖z₀‖ * ‖vaa p‖⁻¹ ≤ R * ‖vaa p‖⁻¹ := by
        refine Qb ?_ (QG.2 (norm_nonneg _))
        exact ga
      have m4 : R * ‖vaa p‖⁻¹ < R * (2 * R)⁻¹ :=
        QI c0 hRpos
      have c5 : ‖z₀‖ * ‖vaa p‖⁻¹ < R * (2 * R)⁻¹ :=
        Q2 m5 m4
      have p9 : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
        have bw : (R : ℝ) ≠ 0 := hRpos.ne'
        have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
        rw [this]
        field_simp [bw]
      have a5 : ‖z₀ / vaa p‖ = ‖z₀‖ * ‖vaa p‖⁻¹ := by
        simp [div_eq_mul_inv]
      have jk : ‖z₀ / vaa p‖ < (1 / 2 : ℝ) := by
        calc
          ‖z₀ / vaa p‖ = ‖z₀‖ * ‖vaa p‖⁻¹ := a5
          _ < R * (2 * R)⁻¹ := c5
          _ = (1 / 2 : ℝ) := p9
      exact Qg jk
    have hE :
        ‖vae m (z₀ / vaa p) - 1‖ ≤
          4 * ‖z₀ / vaa p‖ ^ (m + 1) :=
      vbf (m := m) (z := z₀ / vaa p) o3
    have m1     :
        ‖z₀ / vaa p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1)) := by
      have : ‖z₀ / vaa p‖ = ‖z₀‖ * ‖vaa p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z₀‖ * ‖vaa p‖⁻¹) ^ (m + 1) =
          ‖z₀‖ ^ (m + 1) * (‖vaa p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have ah : ‖z₀‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z₀) ga (m + 1)
      gcongr
    have xd : vaa p ≠ z₀ := by
      intro h
      have : ‖vaa p‖ ≤ R := by
        simp [h, R]
      exact (not_lt_of_ge this) (Xz (by nlinarith [hRpos]) hp)
    have ha : ‖a p‖ = ‖vae m (z₀ / vaa p) - 1‖ := by
      simp [a, Φ, xd, sub_eq_add_neg]
    calc
      ‖a p‖ = ‖vae m (z₀ / vaa p) - 1‖ := ha
      _ ≤ 4 * ‖z₀ / vaa p‖ ^ (m + 1) := by
            simpa [sub_eq_add_neg, add_comm] using hE
      _ ≤ 4 * (R ^ (m + 1) * (‖vaa p‖⁻¹ ^ (m + 1))) := by
            gcongr
      _ = u p := by
            simp [u, mul_assoc, mul_comm]
  have gi : Summable (λ p ↦ ‖a p‖) := by
    refine (Summable.of_norm_bounded_eventually (E := ℝ) (f := λ p ↦ ‖a p‖) (g := u) hu ?_)
    filter_upwards [q3] with p hp
    simpa [Real.norm_eq_abs, Q4 (norm_nonneg (a p))] using hp
  have ge :
      (∏' p : vab f (Set.univ : Set ℂ), (1 + a p)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (R := ℂ) (f := a) (hf := λ p ↦ by
      simpa [a, Φ, add_sub_cancel] using vx p) gi
  have : (∏' p : vab f (Set.univ : Set ℂ), (1 + a p)) =
      vaf m f z₀ z₀ := by
    simp [a, Φ, vaf, vfa]
  exact by
    intro h0
    exact ge (by simpa [this] using h0)
end Complex.Hadamard
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem vcg
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (k : ℕ)
    (s : Finset (vab f (Set.univ : Set ℂ))) :
    DifferentiableOn ℂ (λ z : ℂ ↦ (vag m f s z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have v1 : DifferentiableOn ℂ (vag m f s) (Set.univ : Set ℂ) := by
    exact (vbM m f s).differentiableOn
  have ir : DifferentiableOn ℂ (λ z : ℂ ↦ (z - z₀) ^ k) ((Set.univ : Set ℂ) \ {z₀}) := by
    have : Differentiable ℂ (λ z : ℂ ↦ (z - z₀) ^ k) := by
      fun_prop
    exact this.differentiableOn
  by_cases hk : k = 0
  · subst hk
    simpa [pow_zero] using! (v1.mono (by intro z hz; exact hz.1))
  · have f1 : ∀ z ∈ ((Set.univ : Set ℂ) \ {z₀}), (λ z : ℂ ↦ (z - z₀) ^ k) z ≠ 0 := by
      intro z hz
      have m2 : z ≠ z₀ := by
        simpa [Set.mem_sdiff, QS] using hz.2
      exact Zh _ (Qz.mpr m2)
    have ip :
        DifferentiableOn ℂ (λ z : ℂ ↦ ((z - z₀) ^ k)⁻¹) ((Set.univ : Set ℂ) \ {z₀}) :=
      ir.inv f1
    simpa [div_eq_mul_inv] using! (v1.mono (by intro z hz; exact hz.1)).mul ip
theorem vbV
    (m : ℕ) (f : ℂ → ℂ) (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) : DifferentiableOn ℂ
      (λ z : ℂ ↦ (vac m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have u7 : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have ka : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z; simp
    simp [ka]
  have n3 :=
    vaN
      (m := m) (f := f) h_sum (z₀ := z₀) (k := k)
  refine n3.differentiableOn ?_ u7
  refine Qe ?_
  intro s
  exact vcg (m := m) (f := f) (z₀ := z₀) (k := k) s
theorem vbr
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, DifferentiableOn ℂ (Function.update
          (λ   z : ℂ ↦  (vac m f (Set.univ : Set ℂ) z) /
            (z - z₀) ^ (vad (f := f) z₀).card) z₀
          (limUnder (𝓝[≠] z₀) (λ z : ℂ ↦ (vac m f (Set.univ : Set ℂ) z) /
                (z - z₀) ^ (vad (f := f) z₀).card)))
        (Metric.ball z₀ r) := by
  rcases vbw (m := m) (f := f)
      (h_sum := h_sum) (z₀ := z₀) with ⟨r, hrpos, a58⟩
  refine ⟨r, hrpos, ?_⟩
  have xj : Metric.ball z₀ r ∈ 𝓝 z₀ := QW z₀ hrpos
  have d5    : DifferentiableOn ℂ (λ z : ℂ ↦
        (vac m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (vad (f := f) z₀).card)
      ((Metric.ball z₀ r) \ {z₀}) := by
    have ez :=
      vbV
        (m := m) (f := f) h_sum (z₀ := z₀)
        (k := (vad (f := f) z₀).card)
    refine ez.mono ?_
    intro z hz
    exact ⟨by simp, hz.2⟩
  have hb : BddAbove (norm ∘ (λ z : ℂ ↦ (vac m f (Set.univ : Set ℂ) z) /
      (z - z₀) ^ (vad (f := f) z₀).card) ''
    ((Metric.ball z₀ r) \ {z₀})) := a58
  simpa using
    (Complex.differentiableOn_update_limUnder_of_bddAbove (f := λ z : ℂ ↦
        (vac m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (vad (f := f) z₀).card)
      (s := Metric.ball z₀ r) (c := z₀) xj d5 hb)
theorem vbx
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : AnalyticAt ℂ (Function.update (λ z : ℂ ↦
          (vac m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (vad (f := f) z₀).card) z₀
        (limUnder (𝓝[≠] z₀) (λ z : ℂ ↦ (vac m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (vad (f := f) z₀).card)))
      z₀ := by
  rcases
      vbr
        (m := m) (f := f) h_sum (z₀ := z₀) with ⟨r, hrpos, d5⟩
  let g : ℂ → ℂ :=
    Function.update
      (λ   z : ℂ ↦
        (vac m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (vad (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) λ z : ℂ ↦
        (vac m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (vad (f := f) z₀).card)
  have b4 : ContinuousAt g z₀ :=
    (d5.differentiableAt (QW z₀ hrpos)).continuousAt
  have hd :
      ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ g z := by
    have cu : Metric.ball z₀ r ∈ 𝓝[≠] z₀ := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ?_
      refine ⟨Metric.ball z₀ r, QW z₀ hrpos, ?_⟩
      intro z hz
      exact hz.1
    filter_upwards [cu] with z hz
    exact (d5 z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  simpa [g] using Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd b4
theorem vcb
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ q : ℂ → ℂ,
      AnalyticAt ℂ q z₀ ∧
        q z₀ =
          limUnder (𝓝[≠] z₀) (λ z : ℂ ↦
            (vac m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (vad (f := f) z₀).card) ∧
        ∀ z : ℂ, z ≠ z₀ →
          q z =
            (vac m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (vad (f := f) z₀).card := by
  let q : ℂ → ℂ :=
    Function.update
      (λ   z : ℂ ↦
        (vac m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (vad (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) λ z : ℂ ↦
        (vac m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (vad (f := f) z₀).card)
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [q] using
      vbx
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀)
  · simp [q]
  · intro z hz
    simp [q, Function.update_of_ne hz]
theorem vaU
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) z₀ =
      (vad (f := f) z₀).card := by
  set k : ℕ := (vad (f := f) z₀).card
  let F : ℂ → ℂ := vac m f (Set.univ : Set ℂ)
  let q0 : ℂ → ℂ := λ z ↦ F z / (z - z₀) ^ k
  rcases vcb
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) with
    ⟨q, zr, ou, np⟩
  have v0 : DifferentiableOn ℂ F (Set.univ : Set ℂ) :=
    vau (m := m) (f := f) h_sum
  have m8 : AnalyticAt ℂ F z₀ := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Qe ?_
    intro z
    have : DifferentiableWithinAt ℂ F (Set.univ : Set ℂ) z := v0 z (by simp)
    exact this.differentiableAt (by simp)
  rcases
      vba (m := m) (f := f) (h_sum := h_sum)
      (z₀ := z₀)
    with ⟨ε, hε, u, gc, i2, b7⟩
  let g : ℂ → ℂ := λ z ↦ (vaf m f z₀ z) * u z
  have iv : DifferentiableOn ℂ (vaf m f z₀)
      (Set.univ : Set ℂ) :=
    vaW (m := m) (f := f) (z₀ := z₀) h_sum
  have iw : ContinuousAt (vaf m f z₀) z₀ :=
    (iv z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have tk : ContinuousAt g z₀ := (iw.mul gc.continuousAt)
  have r7 : g z₀ ≠ 0 := by
    have ue : vaf m f z₀ z₀ ≠ 0 :=
      vcG (m := m) (f := f) (z₀ := z₀) h_sum
    exact QL ue i2
  have oy : ∀ᶠ z in 𝓝[≠] z₀, z ∈ (({z₀} : Set ℂ)ᶜ) :=
    ZG
      (self_mem_nhdsWithin : (({z₀} : Set ℂ)ᶜ) ∈ 𝓝[≠] z₀) (λ _ hz ↦ hz)
  have f1 : ∀ᶠ z in 𝓝[≠] z₀, z ≠ z₀ := by
    filter_upwards [oy] with z hz
    simpa [Set.mem_compl_singleton_iff] using hz
  have wl    : Tendsto q0 (𝓝[≠] z₀) (𝓝 (g z₀)) := by
    have i9 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ ε :=
      ZG
        (mem_nhdsWithin_of_mem_nhds (QW z₀ hε)) (λ _ hz ↦ hz)
    have k6 : q0 =ᶠ[𝓝[≠] z₀] g := by
      filter_upwards [i9, f1] with z hz w2
      have hq := b7 z hz w2
      simpa [q0, F, k, g, smul_eq_mul] using hq
    exact (tk.continuousWithinAt.tendsto.congr' k6.symm)
  have a37 : limUnder (𝓝[≠] z₀) q0 = g z₀ := wl.limUnder_eq
  have hq0 : q z₀ ≠ 0 := by
    have kf : q z₀ = limUnder (𝓝[≠] z₀) q0 := by
      simpa [q0, F, k] using ou
    have : q z₀ = g z₀ := kf.trans a37
    exact this.symm ▸ r7
  have io        : (λ z : ℂ ↦ F z) =ᶠ[𝓝[≠] z₀] λ z : ℂ ↦ (z - z₀) ^ k • q z := by
    filter_upwards [f1] with z hz
    have i7 : (z - z₀) ^ k ≠ 0 := Zh _ (Qz.mpr hz)
    have hq : q z = q0 z := by simpa [q0, F, k] using np z hz
    have a0   : (z - z₀) ^ k * q0 z = F z := by
      calc
        (z - z₀) ^ k * q0 z
            = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                simp [q0, div_eq_mul_inv, mul_assoc]
        _ = F z := by
              simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) i7)
    have : F z = (z - z₀) ^ k * q z := by
      calc
        F z = (z - z₀) ^ k * q0 z := a0.symm
        _ = (z - z₀) ^ k * q z := by simp [hq]
    simpa [smul_eq_mul] using this
  have uc : ContinuousAt F z₀ :=
    (v0 z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have ub : ContinuousAt q z₀ := zr.continuousAt
  have qb      : F z₀ = (z₀ - z₀) ^ k • q z₀ := by
    have ht1 : Tendsto F (𝓝[≠] z₀) (𝓝 (F z₀)) := uc.continuousWithinAt.tendsto
    have a7 :
        Tendsto (λ z : ℂ ↦ (z - z₀) ^ k) (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k)) :=
      ((continuousAt_id.sub continuousAt_const).pow k).continuousWithinAt.tendsto
    have ht2 :
        Tendsto (λ z : ℂ ↦ (z - z₀) ^ k • q z) (𝓝[≠] z₀)
          (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      a7.mul (ub.continuousWithinAt.tendsto)
    have a14 : Tendsto F (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      ht2.congr' io.symm
    exact ZW ht1 a14
  have f2   : ∀ᶠ z in 𝓝 z₀, F z = (z - z₀) ^ k • q z := by
    have un : Metric.ball z₀ 1 ∈ 𝓝 z₀ := QW z₀ (by norm_num)
    have px : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ 1 :=
      ZG un (λ _ hz ↦ hz)
    filter_upwards [px] with z _hz
    by_cases d0 : z = z₀
    · subst d0
      simpa using qb
    · have i7    : (z - z₀) ^ k ≠ 0 := Zh _ (Qz.mpr d0)
      have hq : q z = q0 z := by simpa [q0, F, k] using np z d0
      have a0   : (z - z₀) ^ k * q0 z = F z := by
        calc
          (z - z₀) ^ k * q0 z
              = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                  simp [q0, div_eq_mul_inv, mul_assoc]
          _ = F z := by
                simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) i7)
      have : F z = (z - z₀) ^ k * q z := by
        calc
          F z = (z - z₀) ^ k * q0 z := a0.symm
          _ = (z - z₀) ^ k * q z := by simp [hq]
      simpa [smul_eq_mul] using this
  have ib : analyticOrderAt F z₀ = k :=
    (m8.analyticOrderAt_eq_natCast (n := k)).2 ⟨q, zr, hq0, f2⟩
  have xy : analyticOrderNatAt F z₀ = k := by
    simp [analyticOrderNatAt, ib]
  simpa [F, k] using xy
theorem vaH
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    {z₀ : ℂ} (fu : z₀ ≠ 0) :
    analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) z₀ =
      analyticOrderNatAt f z₀ := by
  have hcp :
      analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) z₀ =
        (vad (f := f) z₀).card :=
    vaU (m := m) (f := f) (h_sum := h_sum)
      (z₀ := z₀)
  have mh :
      (vad (f := f) z₀).card = analyticOrderNatAt f z₀ :=
    vaA (hf := hf) (z₀ := z₀) fu
  simpa [mh] using hcp
end Complex.Hadamard
end
section
namespace Complex.Hadamard
open scoped Topology
open Set
lemma vak {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∀ z : ℂ, analyticOrderAt f z ≠ ⊤ := by
  rcases hnot with ⟨z1, e9⟩
  have yl : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := by
    intro z hz
    exact (Differentiable.analyticAt (f := f) hf z)
  have ci : analyticOrderAt f z1 ≠ ⊤ := by
    have : analyticOrderAt f z1 = 0 :=
      (hf.analyticAt z1).analyticOrderAt_eq_zero.2 e9
    simp [this]
  intro z
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hf := yl)
    (U := (Set.univ : Set ℂ)) (x := z1) (y := z) (by simpa using isPreconnected_univ)
    (by simp) (by simp) ci
lemma vdk
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    {B r : ℝ} (hrpos : 0 < r) (hBr : r ≤ B) (aq : ∀ p : vab f (Set.univ : Set ℂ),
      ‖vaa p‖ ≤ B → r ≠ ‖vaa p‖) :
    ∀ u : ℂ, ‖u‖ = r → f u ≠ 0 := by
  intro u hur
  have i2 : u ≠ 0 := by
    intro i2
    subst i2
    have : (0 : ℝ) = r := by simpa using hur
    exact (QH hrpos) this.symm
  intro a46
  have w7 : analyticOrderAt f u ≠ ⊤ :=
    vak (f := f) hf hnot u
  have kp       : analyticOrderNatAt f u ≠ 0 := by
    intro h0
    have hEN : (analyticOrderNatAt f u : ENat) = 0 := by simp [h0]
    have a73 : analyticOrderAt f u = 0 := by
      have b9 : (analyticOrderNatAt f u : ENat) = analyticOrderAt f u :=
        Nat.cast_analyticOrderNatAt (f := f) (z₀ := u) w7
      simpa [b9] using hEN
    have m8 : AnalyticAt ℂ f u := Differentiable.analyticAt (f := f) hf u
    exact ((m8.analyticOrderAt_eq_zero).1 a73) a46
  have ix : 0 < (vad (f := f) u).card := by
    have g6 :=
      vaA (hf := hf) (z₀ := u) i2
    have : 0 < analyticOrderNatAt f u := Zo kp
    simpa [g6] using this
  rcases Finset.card_pos.mp ix with ⟨p, hp⟩
  have ns : vaa p = u :=
    (vai (f := f) (z₀ := u) p).1 hp
  have si : ‖vaa p‖ ≤ B := by
    have : ‖vaa p‖ = r := by simp [ns, hur]
    simpa [this] using hBr
  have : r ≠ ‖vaa p‖ := aq p si
  exact this (by simp [ns, hur])
theorem vbN
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderAt (vac m f (Set.univ : Set ℂ)) z₀ =
      ((vad (f := f) z₀).card : ℕ∞) := by
  let F : ℂ → ℂ := vac m f (Set.univ : Set ℂ)
  have na   :
      analyticOrderNatAt F z₀ = (vad (f := f) z₀).card := by
    simpa [F] using
      (vaU
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀))
  have x7 : DifferentiableOn ℂ F (Set.univ : Set ℂ) := by
    simpa [F] using vau (m := m) (f := f) h_sum
  have d5 : Differentiable ℂ F := by
    intro z
    exact (x7 z (by simp)).differentiableAt (by simp)
  have w7 : analyticOrderAt F z₀ ≠ ⊤ :=
    vak (hf := d5)
      ⟨0, by simp [F, vaC]⟩ z₀
  have b9 : (analyticOrderNatAt F z₀ : ℕ∞) = analyticOrderAt F z₀ :=
    Nat.cast_analyticOrderNatAt (f := F) (z₀ := z₀) w7
  have mz       :
      (analyticOrderNatAt F z₀ : ℕ∞) =
        ((vad (f := f) z₀).card : ℕ∞) := by
    simp [na]
  simpa [F, b9] using mz
theorem vbk
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    {z : ℂ} (hz : ∀ p : vab f (Set.univ : Set ℂ), z ≠ vaa p) :
    vac m f (Set.univ : Set ℂ) z ≠ 0 := by
  let F : ℂ → ℂ := vac m f (Set.univ : Set ℂ)
  have bk : vad (f := f) z = ∅ := by
    ext p
    constructor
    · intro hp
      exact False.elim (hz p ((vai (f := f) (z₀ := z) p).1 hp).symm)
    · intro hp
      simp at hp
  have u6     :
      analyticOrderAt F z = (0 : ℕ∞) := by
    have h :=
      vbN
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z)
    simpa [F, bk] using h
  have m8 : AnalyticAt ℂ F z := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Qe ?_
    intro w
    exact (((vau m f h_sum) w
      (by simp)).differentiableAt (by simp))
  exact (m8.analyticOrderAt_eq_zero).1 u6
theorem vbA
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : vab f (Set.univ : Set ℂ), z ≠ vaa p) :
    logDeriv (vac 1 f (Set.univ : Set ℂ)) z =
      ∑' p : vab f (Set.univ : Set ℂ),
        (1 / (z - vaa p) + 1 / vaa p) :=
  vcB h_sum hz
    (vbk 1 f h_sum hz)
end Hadamard
end Complex
end
section
open Set
open scoped ENNReal
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]
variable {x : X} {r R : ℝ}
open scoped Function
variable {ι : Type*} [LinearOrder ι] [SuccOrder ι]
end Metric
namespace Metric
variable {X : Type*} [PseudoEMetricSpace X]
open scoped Function
variable {ι : Type*} [LinearOrder ι] [SuccOrder ι]
end Metric
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]
variable {x : X} {r R : ℝ}
end Metric
end
section
namespace Complex.Hadamard
open Filter Topology Set Complex
open scoped BigOperators Topology
noncomputable def vaj (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ (analyticOrderNatAt f 0) * vac m f (Set.univ : Set ℂ) z
theorem vas (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (vac m f (Set.univ : Set ℂ)) := by
  intro z
  have x7 :
      DifferentiableOn ℂ (vac m f (Set.univ : Set ℂ)) (Set.univ : Set ℂ) :=
    vau (m := m) (f := f) h_sum
  exact (x7 z (by simp)).differentiableAt (by simp)
theorem vaY (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    AnalyticAt ℂ (vac m f (Set.univ : Set ℂ)) z :=
  (vas m f h_sum).analyticAt z
theorem vbD (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (vaj m f) := by
  have tz : Differentiable ℂ (vac m f (Set.univ : Set ℂ)) := by
    exact vas m f h_sum
  simpa [vaj] using! (Xh.pow (analyticOrderNatAt f 0)).mul tz
theorem vdJ {m : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) {z : ℂ} (hz : f z ≠ 0) : vaj m f z ≠ 0 := by
  have fd : ∀ w : ℂ, analyticOrderAt f w ≠ ⊤ :=
    vak (hf := hf) hnot
  have za : AnalyticAt ℂ f z := hf.analyticAt z
  have ax : analyticOrderNatAt f z = 0 := by
    have : analyticOrderAt f z = 0 := (za.analyticOrderAt_eq_zero).2 hz
    have b9 : (analyticOrderNatAt f z : ℕ∞) = analyticOrderAt f z :=
      Nat.cast_analyticOrderNatAt (f := f) (z₀ := z) (fd z)
    have : (analyticOrderNatAt f z : ℕ∞) = 0 := by simp [b9, this]
    exact_mod_cast this
  have jc : AnalyticAt ℂ (vac m f (Set.univ : Set ℂ)) z := by
    exact vaY m f h_sum z
  by_cases d0 : z = 0
  · subst d0
    have xf : analyticOrderNatAt f 0 = 0 := by simpa using ax
    simp [vaj, xf, vaC]
  · have hp : z ^ (analyticOrderNatAt f 0) ≠ 0 := Zh _ d0
    have bl           :
        analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) z = 0 := by
      simpa [ax] using
        (vaH (m := m) (hf := hf)
          (h_sum := h_sum) (z₀ := z) d0)
    have it        : vac m f (Set.univ : Set ℂ) z ≠ 0 := by
      have f6 :
          Differentiable ℂ (vac m f (Set.univ : Set ℂ)) := by
        exact vas m f h_sum
      have c9 :
          analyticOrderAt (vac m f (Set.univ : Set ℂ)) z ≠ ⊤ :=
        vak (hf := f6)
          ⟨0, by simp [vaC]⟩ z
      have cr          :
          (analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) z : ℕ∞) =
            analyticOrderAt (vac m f (Set.univ : Set ℂ)) z :=
        Nat.cast_analyticOrderNatAt
          (f := vac m f (Set.univ : Set ℂ)) (z₀ := z) c9
      have : analyticOrderAt (vac m f (Set.univ : Set ℂ)) z = 0 := by
        have :
            (analyticOrderNatAt
              (vac m f (Set.univ : Set ℂ)) z : ℕ∞) = 0 := by
          exact_mod_cast bl
        simp [cr] at this
        simpa using this
      exact (jc.analyticOrderAt_eq_zero).1 this
    exact QL hp it
lemma vcr
    (m : ℕ) (f : ℂ → ℂ) (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) 0 = 0 := by
  have f6 :
      Differentiable ℂ (vac m f (Set.univ : Set ℂ)) := by
    exact vas m f h_sum
  have c9 :
      analyticOrderAt (vac m f (Set.univ : Set ℂ)) 0 ≠ ⊤ :=
    vak (hf := f6)
      ⟨0, by simp [vaC]⟩ 0
  have m7 : AnalyticAt ℂ (vac m f (Set.univ : Set ℂ)) 0 :=
    f6.analyticAt 0
  have y0 : vac m f (Set.univ : Set ℂ) 0 ≠ 0 := by
    simp [vaC]
  have : analyticOrderAt (vac m f (Set.univ : Set ℂ)) 0 = 0 :=
    (m7.analyticOrderAt_eq_zero).2 y0
  have b9    :
      (analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) 0 : ℕ∞) =
        analyticOrderAt (vac m f (Set.univ : Set ℂ)) 0 :=
    Nat.cast_analyticOrderNatAt
      (f := vac m f (Set.univ : Set ℂ)) (z₀ := (0 : ℂ)) c9
  have :
      (analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) 0 : ℕ∞) =
        0 := by
    simp [b9, this]
  exact_mod_cast this
theorem vdU
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    analyticOrderNatAt (vaj m f) z = analyticOrderNatAt f z := by
  by_cases d0 : z = 0
  · subst d0
    have af : AnalyticAt ℂ (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) 0 := by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have g4 :
        analyticOrderAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) 0 ≠ ⊤ :=
      vak
        (hf := (Xh.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ 0
    have m7 : AnalyticAt ℂ (vac m f (Set.univ : Set ℂ)) 0 := by
      exact vaY m f h_sum 0
    have y0 :
        analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) 0 = 0 :=
      vcr (m := m) (f := f) h_sum
    have a44  : analyticOrderNatAt (λ z : ℂ ↦ z) 0 = 1 := by
      have ey : Differentiable ℂ (λ z : ℂ ↦ z) := differentiable_id
      have a2   :
          (MeromorphicOn.divisor (λ z : ℂ ↦ z) (Set.univ : Set ℂ)) 0 =
            (analyticOrderNatAt (λ z : ℂ ↦ z) 0 : ℤ) := by
        simpa using
          (vaw
            (f := λ z : ℂ ↦ z) ey 0)
      have yo    : (MeromorphicOn.divisor (λ z : ℂ ↦ z) (Set.univ : Set ℂ)) 0 = 1 := by
        simpa using
          (MeromorphicOn.divisor_sub_const_self (z₀ := (0 : ℂ))
            (U := (Set.univ : Set ℂ)) (by simp))
      have : (analyticOrderNatAt (λ z : ℂ ↦ z) 0 : ℤ) = 1 := by
        simpa [a2] using yo
      exact_mod_cast this
    have eg    :
        analyticOrderNatAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) 0 =
          analyticOrderNatAt f 0 := by
      have a43 : AnalyticAt ℂ (λ z : ℂ ↦ z) 0 := by
        simpa [id] using! (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0)
      simpa [a44] using! (analyticOrderNatAt_pow (hf := a43) (n := analyticOrderNatAt f 0))
    have a0   :
        analyticOrderNatAt (vaj m f) 0 =
          analyticOrderNatAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) 0 +
            analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) 0 := by
      have v2 :
          analyticOrderAt (vac m f (Set.univ : Set ℂ)) 0 ≠ ⊤ :=
        vak
          (hf := vas m f h_sum)
          ⟨0, by simp [vaC]⟩ 0
      simpa [vaj] using!
        analyticOrderNatAt_mul (hf := af) (hg := m7)
          (hf' := g4) (hg' := v2)
    simp [a0, eg, y0]
  · have af    : AnalyticAt ℂ (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) z := by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have g4 :
        analyticOrderAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) z ≠ ⊤ :=
      vak
        (hf := (Xh.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ z
    have eg    : analyticOrderNatAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) z = 0 := by
      have m2 : (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) z ≠ 0 := by
        simp [d0]
      have : analyticOrderAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) z = 0 :=
        ((af).analyticOrderAt_eq_zero).2 m2
      have b9 : (analyticOrderNatAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) z : ℕ∞) =
          analyticOrderAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) z :=
        Nat.cast_analyticOrderNatAt
          (f := λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) (z₀ := z) g4
      have : (analyticOrderNatAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) z : ℕ∞) = 0 := by
        simp [b9, this]
      exact_mod_cast this
    have iu        :
        analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) z =
          analyticOrderNatAt f z :=
      vaH
        (m := m) (hf := hf) (h_sum := h_sum) (z₀ := z) d0
    have m7 : AnalyticAt ℂ (vac m f (Set.univ : Set ℂ)) z := by
      exact vaY m f h_sum z
    have c9 :
        analyticOrderAt (vac m f (Set.univ : Set ℂ)) z ≠ ⊤ :=
      vak
        (hf := vas m f h_sum)
        ⟨0, by simp [vaC]⟩ z
    have a0   :
        analyticOrderNatAt (vaj m f) z =
          analyticOrderNatAt (λ z : ℂ ↦ z ^ analyticOrderNatAt f 0) z +
            analyticOrderNatAt (vac m f (Set.univ : Set ℂ)) z := by
      simpa [vaj] using!
        analyticOrderNatAt_mul (hf := af) (hg := m7)
          (hf' := g4) (hg' := c9)
    simp [a0, eg, iu]
theorem vfF
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (vaj m f) (Set.univ : Set ℂ) =
      MeromorphicOn.divisor f (Set.univ : Set ℂ) := by
  ext z
  have b1 : Differentiable ℂ (vaj m f) :=
    vbD (m := m) f h_sum
  have il : Differentiable ℂ f := hf
  have t0   :
      (MeromorphicOn.divisor (vaj m f) (Set.univ : Set ℂ)) z =
        (analyticOrderNatAt (vaj m f) z : ℤ) := by
    simpa using (vaw (f := vaj m f) b1 z)
  have hfz :
      (MeromorphicOn.divisor f (Set.univ : Set ℂ)) z =
        (analyticOrderNatAt f z : ℤ) := by
    simpa using (vaw (f := f) il z)
  simp [t0, hfz, vdU (m := m) (hf := hf) (h_sum := h_sum) z]
theorem vel
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (λ z : ℂ ↦ f z / vaj m f z) (Set.univ : Set ℂ) = 0 := by
  have x5 : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have b1 : Differentiable ℂ (vaj m f) :=
    vbD (m := m) f h_sum
  have k7 : MeromorphicOn (vaj m f) (Set.univ : Set ℂ) := by
    intro z hz
    exact (b1.analyticAt z).meromorphicAt
  rcases hnot with ⟨z1, e9⟩
  have n2 : vaj m f z1 ≠ 0 :=
    vdJ (m := m) (f := f) hf ⟨z1, e9⟩ h_sum e9
  have u9              : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt f z ≠ ⊤ := by
    intro z fx
    have g3 : meromorphicOrderAt f z1 ≠ ⊤ := by
      have a50 : MeromorphicAt f z1 := x5 z1 (by simp)
      have b4 : ContinuousAt f z1 := (hf.differentiableAt).continuousAt
      have j3 : ∀ᶠ w in 𝓝 z1, f w ≠ 0 :=
        (b4.ne_iff_eventually_ne continuousAt_const).1 e9
      have g5 : ∀ᶠ w in 𝓝[≠] z1, f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds j3
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := a50)).2 g5
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := x5)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) g3
  have jh                :
      ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt (vaj m f) z ≠ ⊤ := by
    intro z fx
    have g3 : meromorphicOrderAt (vaj m f) z1 ≠ ⊤ := by
      have tw : MeromorphicAt (vaj m f) z1 := k7 z1 (by simp)
      have b4 : ContinuousAt (vaj m f) z1 :=
        (b1.differentiableAt).continuousAt
      have j3 : ∀ᶠ w in 𝓝 z1, vaj m f w ≠ 0 :=
        (b4.ne_iff_eventually_ne continuousAt_const).1 n2
      have g5 : ∀ᶠ w in 𝓝[≠] z1, vaj m f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds j3
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := tw)).2 g5
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := k7)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) g3
  have r1                :
      ∀ z ∈ (Set.univ : Set ℂ),
        meromorphicOrderAt (λ z : ℂ ↦ (vaj m f z)⁻¹) z ≠ ⊤ := by
    intro z fx
    have y7 :
        MeromorphicOn (λ z : ℂ ↦ (vaj m f z)⁻¹) (Set.univ : Set ℂ) :=
      k7.inv
    have g3         :
        meromorphicOrderAt (λ z : ℂ ↦ (vaj m f z)⁻¹) z1 ≠ ⊤ := by
      have tc : MeromorphicAt (λ z : ℂ ↦ (vaj m f z)⁻¹) z1 :=
        y7 z1 (by simp)
      have cs : ContinuousAt (vaj m f) z1 :=
        (b1.differentiableAt).continuousAt
      have b4 : ContinuousAt (λ z : ℂ ↦ (vaj m f z)⁻¹) z1 :=
        cs.inv₀ n2
      have xz : (λ z : ℂ ↦ (vaj m f z)⁻¹) z1 ≠ 0 := by
        simpa using inv_ne_zero n2
      have j3 :
          ∀ᶠ w in 𝓝 z1, (λ z : ℂ ↦ (vaj m f z)⁻¹) w ≠ 0 :=
        (b4.ne_iff_eventually_ne continuousAt_const).1 xz
      have g5 :
          ∀ᶠ w in 𝓝[≠] z1, (λ z : ℂ ↦ (vaj m f z)⁻¹) w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds j3
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := tc)).2 g5
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := y7)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) g3
  have ff : MeromorphicOn.divisor (vaj m f) (Set.univ : Set ℂ) =
      MeromorphicOn.divisor f (Set.univ : Set ℂ) :=
    vfF (m := m) (hf := hf) (h_sum := h_sum)
  calc
    MeromorphicOn.divisor (λ z : ℂ ↦ f z / vaj m f z) (Set.univ : Set ℂ)
        = MeromorphicOn.divisor
            (λ z : ℂ ↦ f z * (vaj m f z)⁻¹) (Set.univ : Set ℂ) := by
            simp [div_eq_mul_inv]
    _ = MeromorphicOn.divisor f (Set.univ : Set ℂ) +
          MeromorphicOn.divisor (λ z : ℂ ↦ (vaj m f z)⁻¹) (Set.univ : Set ℂ) := by
          simpa using (MeromorphicOn.divisor_fun_mul (U := (Set.univ : Set ℂ))
            (f₁ := f) (f₂ := λ z ↦ (vaj m f z)⁻¹) x5 (k7.inv)
            u9 r1)
    _ = MeromorphicOn.divisor f (Set.univ : Set ℂ) -
          MeromorphicOn.divisor (vaj m f) (Set.univ : Set ℂ) := by
          simp [sub_eq_add_neg]
    _ = 0 := by
          simp [ff]
theorem vdu
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z : ℂ, f z =
      H z * z ^ (analyticOrderNatAt f 0) * vac m f (Set.univ : Set ℂ) z := by
  let denom : ℂ → ℂ := vaj m f
  let q : ℂ → ℂ := λ z ↦ f z / denom z
  have b1 : Differentiable ℂ denom :=
    vbD (m := m) f h_sum
  have w5 : MeromorphicOn q (Set.univ : Set ℂ) := by
    intro z fx
    have a49 : MeromorphicAt f z := (hf.analyticAt z).meromorphicAt
    have tv : MeromorphicAt denom z := (b1.analyticAt z).meromorphicAt
    simpa [q, denom, div_eq_mul_inv] using! (a49.mul tv.inv)
  let H : ℂ → ℂ := toMeromorphicNFOn q (Set.univ : Set ℂ)
  have hNF : MeromorphicNFOn H (Set.univ : Set ℂ) :=
    meromorphicNFOn_toMeromorphicNFOn q (Set.univ : Set ℂ)
  have fg    : MeromorphicOn.divisor H (Set.univ : Set ℂ) = 0 := by
    have yn : MeromorphicOn.divisor q (Set.univ : Set ℂ) = 0 :=
      vel (m := m) (f := f) (hf := hf)
        (hnot := hnot) (h_sum := h_sum)
    simpa [H, yn] using
      (MeromorphicOn.divisor_of_toMeromorphicNFOn
        (f := q) (U := (Set.univ : Set ℂ)) w5)
  have hA : AnalyticOnNhd ℂ H (Set.univ : Set ℂ) := by
    have :
        (0 : Function.locallyFinsuppWithin (Set.univ : Set ℂ) ℤ) ≤
          MeromorphicOn.divisor H (Set.univ : Set ℂ) := by
      simp [fg]
    exact (MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd (h₁f := hNF)).1 (by simp [fg])
  have d1 : Differentiable ℂ H := by
    intro z
    exact (hA z (by simp)).differentiableAt
  rcases hnot with ⟨z1, e9⟩
  have n2 : denom z1 ≠ 0 :=
    vdJ (m := m) (f := f) hf ⟨z1, e9⟩ h_sum e9
  have a26 : AnalyticAt ℂ q z1 := by
    have tx : AnalyticAt ℂ denom z1 := b1.analyticAt z1
    exact (hf.analyticAt z1).div tx n2
  have wu : MeromorphicNFAt q z1 := a26.meromorphicNFAt
  have nn : toMeromorphicNFAt q z1 = q := (toMeromorphicNFAt_eq_self (f := q) (x := z1)).2 wu
  have hH1 : H z1 = q z1 := by
    have hx : z1 ∈ (Set.univ : Set ℂ) := by simp
    have : toMeromorphicNFOn q (Set.univ : Set ℂ) z1 = toMeromorphicNFAt q z1 z1 :=
      (toMeromorphicNFOn_eq_toMeromorphicNFAt (f := q) (U := (Set.univ : Set ℂ)) w5 hx)
    simpa [H, nn] using this
  have vf : H z1 ≠ 0 := by
    have : q z1 ≠ 0 := XQ e9 n2
    simpa [hH1] using this
  have fr : ∀ z : ℂ, analyticOrderAt H z ≠ ⊤ := by
    exact vak (hf := d1) ⟨z1, vf⟩
  have t8               : ∀ z : ℂ, analyticOrderNatAt H z = 0 := by
    intro z
    have wa :
        (MeromorphicOn.divisor H (Set.univ : Set ℂ)) z = (analyticOrderNatAt H z : ℤ) := by
      simpa using (vaw (f := H) d1 z)
    have : (MeromorphicOn.divisor H (Set.univ : Set ℂ)) z = 0 := by
      simp [fg]
    have : (analyticOrderNatAt H z : ℤ) = 0 := by simpa [wa] using this
    exact_mod_cast this
  have fs : ∀ z : ℂ, H z ≠ 0 := by
    intro z
    have b9 : (analyticOrderNatAt H z : ℕ∞) = analyticOrderAt H z :=
      Nat.cast_analyticOrderNatAt (f := H) (z₀ := z) (fr z)
    have : analyticOrderAt H z = 0 := by
      have : (analyticOrderNatAt H z : ℕ∞) = 0 := by exact_mod_cast (t8 z)
      simpa [b9] using this
    exact ((hA z (by simp)).analyticOrderAt_eq_zero).1 this
  have hfA : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := λ z fx ↦ hf.analyticAt z
  have ys : AnalyticOnNhd ℂ denom (Set.univ : Set ℂ) := λ z fx ↦ b1.analyticAt z
  have sg : AnalyticOnNhd ℂ (λ z ↦ H z * denom z) (Set.univ : Set ℂ) :=
    (hA.mul ys)
  have sv     : f =ᶠ[𝓝 z1] λ z ↦ H z * denom z := by
    have x8 : ∀ᶠ z in 𝓝 z1, denom z ≠ 0 :=
      (b1.differentiableAt.continuousAt.ne_iff_eventually_ne continuousAt_const).1 n2
    have qh      : H =ᶠ[𝓝 z1] q := by
      have hx : z1 ∈ (Set.univ : Set ℂ) := by simp
      have h7 :
          toMeromorphicNFOn q (Set.univ : Set ℂ) =ᶠ[𝓝 z1] toMeromorphicNFAt q z1 := by
        simpa [H] using (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (f := q)
          (U := (Set.univ : Set ℂ)) w5 hx)
      simpa [H, nn] using h7
    filter_upwards [x8, qh] with z wb je
    have pu : q z * denom z = f z := by
      dsimp [q]
      field_simp [wb]
    calc
      f z = q z * denom z := pu.symm
      _ = H z * denom z := by simp [je]
  have ez : f = λ z ↦ H z * denom z :=
    AnalyticOnNhd.eq_of_eventuallyEq (hf := hfA) (hg := sg) sv
  refine ⟨H, d1, fs, ?_⟩
  intro z
  have th : f z = H z * denom z := congrArg (λ g ↦ g z) ez
  simpa [denom, vaj, mul_assoc, mul_left_comm, mul_comm] using th
end Complex.Hadamard
end
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
variable {E : Type*} [NormedAddCommGroup E]
lemma vaz {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : ‖z‖ ≤ |r| := by
  have c7 : z ∈ closedBall (0 : E) |r| := (toClosedBall r D).supportWithinDomain hz
  simpa [mem_closedBall, dist_zero_right] using c7
lemma vaO {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : ‖z‖ ≤ |r|) : toClosedBall r D z = D z := by
  have c7 : z ∈ closedBall (0 : E) |r| := by
    simpa [mem_closedBall, dist_zero_right] using hz
  simpa using toClosedBall_eval_within (f := D) c7
lemma vaX
    {D : locallyFinsupp E ℤ} {r : ℝ} {z : E} (rd : z ∈ D.support) (ak : ‖z‖ ≤ |r|) :
    z ∈ (toClosedBall r D).support := by
  rw [QF]
  rw [vaO ak]
  rwa [QF] at rd
lemma vdo {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : z ∈ D.support := by
  have a5 : ‖z‖ ≤ |r| := vaz hz
  rw [QF] at hz ⊢
  rw [vaO a5] at hz
  exact hz
noncomputable def vbh {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : locallyFinsupp E ℤ) (R : ℝ) : ℝ := by
  classical
  exact
    (((finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset).filter
      (λ z ↦ z ≠ (0 : E))).sum λ z ↦ (D z : ℝ)
end Function.locallyFinsuppWithin
namespace Function.locallyFinsuppWithin
theorem vbp
    {R : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hR : R ≠ 0) :
    logCounting (divisor f ⊤) R =
      circleAverage (log ‖f ·‖) 0 R - log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have eo : Meromorphic f := λ z ↦ (hf.analyticAt z).meromorphicAt
  simpa [top_eq_univ] using
    logCounting_divisor_eq_circleAverage_sub_const (f := f) eo hR
end Function.locallyFinsuppWithin
end
section
namespace Real
theorem veA {x : ℝ} (hx : 0 ≤ x) :
    log (1 + exp x) ≤ x + log 2 := by
  have a52 : (1 : ℝ) ≤ exp x := by
    simpa using (one_le_exp_iff.2 hx)
  have mr : 1 + exp x ≤ 2 * exp x := by linarith
  have b2 : log (1 + exp x) ≤ log (2 * exp x) :=
    Ql (by positivity) mr
  calc
    log (1 + exp x) ≤ log (2 * exp x) := b2
    _ = log 2 + x := by simp [log_mul, add_comm]
    _ = x + log 2 := by ring
theorem vdP {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (nj : y ≤ exp x) :
    log (1 + y) ≤ x + log 2 := by
  have a4 : 0 < (1 : ℝ) + y := by linarith
  have a3 : (1 : ℝ) + y ≤ 1 + exp x := by linarith
  exact (Ql a4 a3).trans (veA hx)
theorem vfD {x y : ℝ} (hy : 0 ≤ y) (nj : log (1 + y) ≤ x) :
    y ≤ exp x := by
  have a4 : 0 < (1 : ℝ) + y := by linarith
  have sj : 1 + y ≤ exp x := (Z2 a4).1 nj
  linarith
theorem vgo (x : ℝ) : -log⁺ x⁻¹ ≤ log x := by
  linarith [posLog_sub_posLog_inv (x := x), posLog_nonneg (x := x)]
end Real
end
section
namespace Real
end Real
end
section
namespace Real
variable {α E : Type*} [SeminormedAddCommGroup E]
theorem veQ (w : E) :
    Real.log ‖w‖ ≤ Real.log (1 + ‖w‖) := by
  by_cases h0 : ‖w‖ = 0
  · simp [h0]
  · have a4 : 0 < ‖w‖ := ZT (norm_nonneg w) (Ne.symm h0)
    exact Ql a4 (by linarith [norm_nonneg w])
variable {F : Type*} [NormedAddCommGroup F]
theorem veb {z : F} {r : ℝ} (hz : ‖z‖ ≤ r) :
    0 ≤ Real.log (r * ‖z‖⁻¹) := by
  by_cases d0 : z = 0
  · simp [d0]
  · have dq : 0 < ‖z‖ := Qi.2 d0
    have : (1 : ℝ) ≤ r * ‖z‖⁻¹ := by
      have : (1 : ℝ) ≤ r / ‖z‖ := (Xy dq).2 hz
      simpa [div_eq_mul_inv] using this
    exact Qs this
theorem vcu {z : F} {R : ℝ} (d0 : z ≠ 0)
    (hz : ‖z‖ ≤ R) :
    Real.log 2 ≤ Real.log ((2 * R) * ‖z‖⁻¹) := by
  have dq : 0 < ‖z‖ := Qi.2 d0
  have b75 : (1 : ℝ) ≤ R / ‖z‖ := (Xy dq).2 hz
  have ma : (2 : ℝ) ≤ (2 * R) * ‖z‖⁻¹ := by
    have : (2 : ℝ) ≤ 2 * (R / ‖z‖) := by nlinarith
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  exact Ql (by norm_num) ma
theorem vdT
    {f : α → E} {r : α → ℝ} {C ρ τ : ℝ} (hC : 0 ≤ C) (hr : ∀ x, 1 ≤ r x) (qt : ρ ≤ τ)
    (g7 : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ ρ)) : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ) := by
  intro x
  refine (g7 x).trans (Qq.2 ?_)
  exact Qa (Za (hr x) qt) hC
theorem ved
    {f : α → E} {r : α → ℝ} {C ρ τ : ℝ} (hC : 0 ≤ C) (hr : ∀ x, 1 ≤ r x) (qt : ρ ≤ τ)
    (b2 : ∀ x, Real.log (1 + ‖f x‖) ≤ C * (r x) ^ ρ) : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ) := by
  intro x
  have a7 : (r x) ^ ρ ≤ (r x) ^ τ :=
    Za (hr x) qt
  have xp : Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ :=
    (b2 x).trans (Qa a7 hC)
  exact Real.vfD (norm_nonneg (f x)) xp
theorem vca
    {f : α → E} {r : α → ℝ} {C τ : ℝ} (hC : 0 < C) (hτ : 0 ≤ τ)
    (hr : ∀ x, 1 ≤ r x) (g7 : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C' > 0, ∀ x, Real.log (1 + ‖f x‖) ≤ C' * (r x) ^ τ := by
  refine ⟨C + Real.log 2, by
    have xu : 0 ≤ Real.log 2 := Qs (by norm_num)
    linarith, ?_⟩
  intro x
  have hX : (1 : ℝ) ≤ (r x) ^ τ := Xm (hr x) hτ
  have hB : 0 ≤ C * (r x) ^ τ :=
    Qk hC.le (Qm (Qc zero_le_one (hr x)) _)
  have b2 :
      Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ + Real.log 2 :=
    Real.vdP (norm_nonneg _) hB (g7 x)
  have bh : 0 ≤ Real.log 2 := Qs (by norm_num)
  nlinarith [b2, hX, bh]
theorem vdc
    {f : α → E} {r : α → ℝ} {τ : ℝ} {n : ℕ} (hr : ∀ x, 1 ≤ r x) (hτn : τ < (n : ℝ))
    (g7 : ∃ C > 0, ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C > 0, ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ n) := by
  rcases g7 with ⟨C, d4, hC⟩
  have wh :
      ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ (n : ℝ)) :=
    vdT
      (f := f) (r := r) d4.le hr (Qg hτn) hC
  refine ⟨C, d4, ?_⟩
  intro x
  have a7 : (r x) ^ (n : ℝ) = (r x) ^ n := Real.rpow_natCast (r x) n
  simpa [a7] using wh x
theorem vcx {x r : ℝ} (hx : 0 ≤ x)
    (hr : r ≤ 2 * max x 1) :  1 + r ≤ 3 * (1 + x) := by
  have w9 : max x 1 ≤ 1 + x := max_le_iff.2 ⟨by linarith, by linarith⟩
  nlinarith
theorem vdw
    {A B x y τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hτ : 0 ≤ τ) (nj : x ≤ B * y) : Real.exp (A * x ^ τ) ≤ Real.exp ((A * B ^ τ) * y ^ τ) := by
  refine Qq.2 ?_
  have a7 : x ^ τ ≤ (B * y) ^ τ := Q5 hx nj hτ
  have d6 : (B * y) ^ τ = B ^ τ * y ^ τ := by
    simpa using (QM (x := B) (y := y) (z := τ) hB hy)
  simpa [mul_assoc] using Qa (a7.trans_eq d6) hA
theorem vaG {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ τ : ℝ, ρ < τ ∧ τ < (Nat.floor ρ + 1 : ℝ) ∧ 0 ≤ τ ∧ Nat.floor τ = Nat.floor ρ := by
  set m : ℕ := Nat.floor ρ
  set τ : ℝ := (ρ + (m + 1 : ℝ)) / 2
  have hm : ρ < (m + 1 : ℝ) := by simpa [m] using Zl (a := ρ)
  have hτ : ρ < τ := by dsimp [τ]; linarith
  have f5 : τ < (m + 1 : ℝ) := by dsimp [τ]; linarith
  have hτ_nonneg : 0 ≤ τ := Qc hρ (Qg hτ)
  have g1 : Nat.floor τ = m := by
    have pa : (m : ℝ) ≤ τ := Qc (ZO hρ) (Qg hτ)
    have ji : τ < (m : ℝ) + 1 := by simpa [add_assoc, add_comm, add_left_comm] using f5
    exact (Wm hτ_nonneg).2 ⟨pa, ji⟩
  exact ⟨τ, hτ, by simpa [m] using f5, hτ_nonneg, by simpa [m] using g1⟩
open Metric Complex
theorem vcJ {f : ℂ → ℂ} {C ρ R : ℝ}
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) |R|) : log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
  have g9 : ‖z‖ = |R| := by
    simpa [X4, dist_zero_right] using hz
  simpa [g9] using Qc (veQ (f z)) (hC z)
end Real
end
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
theorem vdM {f : ℂ → ℂ} {ρ C : ℝ} (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (s0 : 0 < R) :
    logCounting (divisor f (Set.univ : Set ℂ)) R
      ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR : R ≠ 0 := QH s0
  have b7 :=
    vbp (f := f) hf hR
  have ik : MeromorphicOn f (sphere (0 : ℂ) |R|) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have a66 : CircleIntegrable (λ z : ℂ ↦ log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm ik
  have z6 : ∀ z ∈ sphere (0 : ℂ) |R|,
      log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
    intro z hz
    exact vcJ hC hz
  have z8 :
      circleAverage (λ z : ℂ ↦ log ‖f z‖) 0 R ≤ C * (1 + |R|) ^ ρ :=
    circleAverage_mono_on_of_le_circle (c := (0 : ℂ)) (R := R)
      (f := λ z ↦ log ‖f z‖) a66 z6
  calc
    logCounting (divisor f (Set.univ : Set ℂ)) R
        = circleAverage (λ z : ℂ ↦ log ‖f z‖) 0 R
            - log ‖meromorphicTrailingCoeffAt f 0‖ := by
            simpa [top_eq_univ] using b7
    _ ≤ circleAverage (λ z : ℂ ↦ log ‖f z‖) 0 R
          + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          have :
              -log ‖meromorphicTrailingCoeffAt f 0‖
                ≤ |log ‖meromorphicTrailingCoeffAt f 0‖| :=
            neg_le_abs (log ‖meromorphicTrailingCoeffAt f 0‖)
          linarith
    _ ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          nlinarith [z8]
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
theorem vcF {D : locallyFinsupp E ℤ} (f8 : 0 ≤ D)
    {R : ℝ} (hR : 1 ≤ R) :
    (log 2) * vbh D R ≤ logCounting D (2 * R) := by
  classical
  have s0 : 0 < R := Qf (by norm_num : (0 : ℝ) < 1) hR
  set r : ℝ := 2 * R
  have hrpos : 0 < r := by dsimp [r]; nlinarith
  let Dr := toClosedBall r D
  have q9 : Set.Finite Dr.support := Dr.finiteSupport (isCompact_closedBall (0 : E) |r|)
  let F : Finset E := q9.toFinset
  let SR : Finset E :=
    (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset
  let S : Finset E := SR.filter λ z ↦ z ≠ (0 : E)
  have uw     : S ⊆ F := by
    intro z cw
    have o2 : z ∈ SR := (QA.1 cw).1
    have ak : z ∈ (toClosedBall R D).support := by
      exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
        o2
    have g2 : ‖z‖ ≤ R := by
      have := vaz ak
      simpa [Zj s0] using this
    have aj : ‖z‖ ≤ |r| := by
      have : ‖z‖ ≤ r := Qc g2 (by dsimp [r]; nlinarith)
      simpa [Zj hrpos] using this
    have rd : z ∈ D.support := vdo ak
    have : z ∈ Dr.support := by
      simpa [Dr] using
        vaX (D := D) (r := r) rd aj
    exact q9.mem_toFinset.2 this
  have bg           :
      logCounting D r
        = (F.sum λ z ↦ (Dr z : ℝ) * log (r * ‖z‖⁻¹)) + (D 0 : ℝ) * log r := by
    have wo : Function.support (λ z ↦ (Dr z : ℝ) * log (r * ‖z‖⁻¹)) ⊆ F := by
      intro z hz
      have : Dr z ≠ 0 := by
        by_contra h0
        simp [QF, h0] at hz
      have : z ∈ Dr.support := by simpa [QF] using this
      exact q9.mem_toFinset.2 this
    simp [logCounting, Dr, r,
      finsum_eq_sum_of_support_subset (f := λ z ↦ (Dr z : ℝ) * log (r * ‖z‖⁻¹)) (s := F) wo]
  have c8      :
      (log 2) * (S.sum λ z ↦ (D z : ℝ))
        ≤ F.sum (λ z ↦ (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := by
    have al           : ∀ z ∈ F, 0 ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z rc
      have fw : z ∈ Dr.support := q9.mem_toFinset.1 rc
      have vm : 0 ≤ Dr z := by
        have a70 : 0 ≤ D z := f8 z
        have ne : Dr z = D z :=
          vaO (vaz fw)
        simpa [ne] using a70
      have b2 : 0 ≤ log (r * ‖z‖⁻¹) := by
        have n1 : ‖z‖ ≤ r := by
          have a5 := vaz fw
          simpa [Zj hrpos] using a5
        exact veb n1
      exact Qk (by exact_mod_cast vm) b2
    have rz     :
        S.sum (λ z ↦ (Dr z : ℝ) * log (r * ‖z‖⁻¹))
          ≤ F.sum (λ z ↦ (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
      Finset.sum_le_sum_of_subset_of_nonneg uw (by
        intro z rc _; exact al z rc)
    have jv       : ∀ z ∈ S, (log 2) * (D z : ℝ) ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z cw
      have d0 : z ≠ (0 : E) := (QA.1 cw).2
      have g2           : ‖z‖ ≤ R := by
        have o2 : z ∈ SR := (QA.1 cw).1
        have rb : z ∈ (toClosedBall R D).support := by
          exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
            o2
        have a5 := vaz rb
        simpa [Zj s0] using a5
      have m6 : log 2 ≤ log (r * ‖z‖⁻¹) := by
        simpa [r] using vcu d0 g2
      have n5 : 0 ≤ D z := f8 z
      have ch : z ∈ closedBall (0 : E) |r| := by
        have : ‖z‖ ≤ r := Qc g2 (by dsimp [r]; nlinarith)
        simpa [mem_closedBall, dist_zero_right, Zj hrpos] using this
      have ne : Dr z = D z := by
        have dr : ‖z‖ ≤ |r| := by
          simpa [mem_closedBall, dist_zero_right] using ch
        simpa [Dr] using vaO (D := D) (r := r) (z := z) dr
      have : (log 2) * (D z : ℝ) ≤ (log (r * ‖z‖⁻¹)) * (D z : ℝ) :=
        Qb m6 (by exact_mod_cast n5)
      simpa [ne, mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (log 2) * (S.sum λ z ↦ (D z : ℝ))
          = S.sum (λ z ↦ (log 2) * (D z : ℝ)) := by simp [QO]
      _ ≤ S.sum (λ z ↦ (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
        Qt λ z hz ↦ jv z hz
      _ ≤ F.sum (λ z ↦ (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := rz
  have y1 : 0 ≤ (D 0 : ℝ) * log r := by
    have dm : 0 ≤ D 0 := f8 0
    have xr : 0 ≤ log r := Qs (by nlinarith [hR])
    exact Qk (by exact_mod_cast dm) xr
  have : (log 2) * (S.sum λ z ↦ (D z : ℝ)) ≤ logCounting D r := by
    rw [bg]
    nlinarith [c8, y1]
  simpa [vbh, r, S, SR] using this
theorem vcO {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR : 1 ≤ R) :
    vbh (divisor f (Set.univ : Set ℂ)) R
      ≤ (C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖|) / log 2 := by
  have s0 : 0 < R := Qf (by norm_num : (0 : ℝ) < 1) hR
  have s3 : 0 < log 2 := Wg (by norm_num : (1 : ℝ) < 2)
  have et   :
      (log 2) * vbh (divisor f (Set.univ : Set ℂ)) R
        ≤ logCounting (divisor f (Set.univ : Set ℂ)) (2 * R) :=
    vcF
      (D := divisor f (Set.univ : Set ℂ))
      (ZP
        (hf.differentiableOn.analyticOnNhd isOpen_univ)) hR
  have a12  :
      logCounting (divisor f (Set.univ : Set ℂ)) (2 * R)
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    have a74 : 0 < 2 * R := by nlinarith [s0]
    simpa using vdM (f := f) (ρ := ρ) (C := C) hf hC
      (R := 2 * R) a74
  have a0   :
      (log 2) * vbh (divisor f (Set.univ : Set ℂ)) R
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| :=
    et.trans a12
  have ek    :
      vbh (divisor f (Set.univ : Set ℂ)) R * log 2
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using a0
  exact (le_div_iff₀ s3).2 ek
end Function.locallyFinsuppWithin
end
section
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem Differentiable.divisor_nonneg {f : ℂ → E} (hf : Differentiable ℂ f) :
    0 ≤ MeromorphicOn.divisor f (univ : Set ℂ) :=
  ZP (hf.differentiableOn.analyticOnNhd isOpen_univ)
end
section
noncomputable section
open scoped BigOperators
open Filter
namespace Real
lemma vgi {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) ≤ x := by
  have a1 : 0 < x := Qf (by norm_num : (0 : ℝ) < 1) hx
  have k9 : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2) hx
  have ii : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := by
    simpa using (ZO k9)
  exact (Real.le_logb_iff_rpow_le (b := (2 : ℝ))
    (x := (⌊Real.logb 2 x⌋₊ : ℝ)) (y := x)
    (by norm_num : (1 : ℝ) < 2) a1).1 ii
lemma veH {x : ℝ} (hx : 1 ≤ x) :
    x < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1) := by
  have a1 : 0 < x := Qf (by norm_num : (0 : ℝ) < 1) hx
  have c5 : Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
    simpa using (Zl (Real.logb 2 x))
  exact (Real.logb_lt_iff_lt_rpow (b := (2 : ℝ)) (x := x)
    (y := (⌊Real.logb 2 x⌋₊ : ℝ) + 1)
    (by norm_num : (1 : ℝ) < 2) a1).1 c5
lemma vfO {r0 x : ℝ} {k : ℕ} (a8 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ x := by
  have k5 : r0 ≠ 0 := QH a8
  have f9 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := Qp hx a8.le
    simpa [k5] using this
  have a3 : (2 : ℝ) ^ (k : ℝ) ≤ x / r0 := by
    have := Real.vgi (x := x / r0) f9
    simpa [hk] using this
  have := Qa a3 a8.le
  have jp : r0 * (x / r0) = x := by
    field_simp [k5]
  simpa [mul_assoc, jp] using this
lemma vfS {r0 x : ℝ} {k : ℕ} (a8 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    x ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  have k5 : r0 ≠ 0 := QH a8
  have f9 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := Qp hx a8.le
    simpa [k5] using this
  have c5 : x / r0 < (2 : ℝ) ^ ((k : ℝ) + 1) := by
    have := Real.veH (x := x / r0) f9
    simpa [hk] using this
  have := QI c5 a8
  have jp : r0 * (x / r0) = x := by
    field_simp [k5]
  exact Qg (by simpa [mul_assoc, jp] using this)
lemma vgu (A : ℝ) :
    ∃ k0 : ℕ, ∀ n ≥ k0, A ≤ (2 : ℝ) ^ n := by
  have du : Tendsto (λ n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
  exact eventually_atTop.1 ((tendsto_atTop.1 du) A)
lemma vcN
    {r0 : ℝ} {k0 kk : ℕ} (a8 : 0 < r0)
    (db : ∀ n ≥ k0, (1 / r0 : ℝ) ≤ (2 : ℝ) ^ n) (sz : k0 ≤ kk + 1) :
    (1 : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) := by
  have k5 : r0 ≠ 0 := QH a8
  have ki : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ (kk + 1) := db (kk + 1) sz
  have o7        : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ ((kk : ℝ) + 1) := by
    have b9    : (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ (kk + 1) := by
      calc
        (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ ((kk + 1 : ℕ) : ℝ) := by
          simp [Nat.cast_add, Nat.cast_one]
        _ = (2 : ℝ) ^ (kk + 1) := by
          simpa using (Real.rpow_natCast (2 : ℝ) (kk + 1))
    simpa [b9] using ki
  have : (r0 * (1 / r0) : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) :=
    Qa o7 a8.le
  simpa [one_div, k5, mul_assoc] using this
lemma vcZ {r0 ρ : ℝ} (k : ℕ)
    (a8 : 0 < r0) (hρ : 0 ≤ ρ) :
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
      ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have a62  : |2 * Rk| = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
    have b3 : 0 ≤ (2 : ℝ) * Rk := by
      have : 0 ≤ Rk := by
        dsimp [Rk]
        exact Qk a8.le (Qg (Qv (by norm_num) _))
      nlinarith
    have a0   : (2 : ℝ) * Rk = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
      dsimp [Rk]
      calc
        (2 : ℝ) * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))
            = (2 * r0) * (2 : ℝ) ^ ((k : ℝ) + 1) := by ring
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (1 : ℝ)) := by
              simp [Zf, mul_assoc]
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * 2) := by simp [ZF]
        _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by ring
    calc
      |2 * Rk| = 2 * Rk := Q4 b3
      _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := a0
  have e7    :
      (1 + |2 * Rk|) ≤ (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := by
        simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)))
      simpa [Real.rpow_natCast] using this
    have h9 :
        1 + |2 * Rk| ≤ (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      rw [a62]
      simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        (Wk h1 ((4 * r0) * (2 : ℝ) ^ (k : ℝ)))
    have f2   :
        (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ)
          = (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      ring
    exact h9.trans (Q8 f2)
  have t6 : 0 ≤ (1 + |2 * Rk|) := by linarith [Z6 (2 * Rk)]
  have :
      (1 + |2 * Rk|) ^ ρ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ :=
    Q5 t6 e7 hρ
  have d6     :
      ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ
        = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := by
    have h1 : 0 ≤ (1 + 4 * r0) := by nlinarith [a8.le]
    have h2 : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
      Qg (Qv (by norm_num) _)
    simpa using (QM h1 h2 (z := ρ))
  have a7   : ((2 : ℝ) ^ (k : ℝ)) ^ ρ = ((2 : ℝ) ^ ρ) ^ k := by
    have i0 : (0 : ℝ) ≤ 2 := by norm_num
    calc
      ((2 : ℝ) ^ (k : ℝ)) ^ ρ = (2 : ℝ) ^ ((k : ℝ) * ρ) := by
        simp [Xa]
      _ = ((2 : ℝ) ^ ρ) ^ (k : ℝ) := by
        simpa [mul_comm] using
          (Xa (x := (2 : ℝ)) (y := ρ) (z := (k : ℝ)) i0)
      _ = ((2 : ℝ) ^ ρ) ^ k := by
        simp [Real.rpow_natCast]
  calc
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
        = (1 + |2 * Rk|) ^ ρ := by rfl
    _ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ := this
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := d6
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
      simpa [mul_assoc] using congrArg (λ t ↦ (1 + 4 * r0) ^ ρ * t) a7
lemma vdg {α : Type*} [Fintype α] {a : α → ℝ}
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (p8 : ∀ x, 0 ≤ a x)
    (ms : ∀ x, R ≤ a x) :
    (∑' x : α, (a x)⁻¹ ^ τ) ≤ (Fintype.card α : ℝ) * (R⁻¹ ^ τ) := by
  have c8 :
      (∑ x : α, (a x)⁻¹ ^ τ) ≤ ∑ _x : α, R⁻¹ ^ τ := by
    refine Qt ?_
    intro x _hx
    have c0 : (a x)⁻¹ ≤ R⁻¹ := by
      simpa using (inv_anti₀ hR (ms x))
    exact Q5 (QG.2 (p8 x)) c0 hτ.le
  simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_comm] using c8
lemma vdN (r0 τ : ℝ) (k : ℕ) (a8 : 0 ≤ r0) :
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
      (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
  have n7 : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    Qg (Qv (by norm_num : (0 : ℝ) < 2) _)
  calc
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0 * (2 : ℝ) ^ (k : ℝ)) ^ (-τ) := by
      simpa using (X3 (r0 * (2 : ℝ) ^ (k : ℝ)) τ).symm
    _ = r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
      simpa using (QM a8 n7 (z := -τ))
    _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
      have a25 : r0 ^ (-τ) = (r0⁻¹ : ℝ) ^ τ := by
        simp [X3]
      have h2' : ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = ((2 : ℝ) ^ (-τ)) ^ k := by
        have i0 : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
        calc
          ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = (2 : ℝ) ^ ((k : ℝ) * (-τ)) := by
            exact (Xa (x := (2 : ℝ)) (y := (k : ℝ)) (z := -τ)
              i0).symm
          _ = (2 : ℝ) ^ ((-τ) * (k : ℝ)) := by ring_nf
          _ = ((2 : ℝ) ^ (-τ)) ^ (k : ℝ) := by
            exact Xa (x := (2 : ℝ)) (y := -τ) (z := (k : ℝ)) i0
          _ = ((2 : ℝ) ^ (-τ)) ^ k := by
            simp [Real.rpow_natCast]
      calc
        r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ))
            = (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
              rw [a25]
        _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
              rw [h2']
lemma vfQ (ρ τ : ℝ) :
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
  have zm : (0 : ℝ) < (2 : ℝ) := by norm_num
  calc
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ (ρ + (-τ)) := by ring_nf
    _ = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
      simp [Zf zm]
lemma veW (ρ τ : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ (ρ - τ)) ^ k =
      ((2 : ℝ) ^ ρ) ^ k * (((2 : ℝ) ^ (-τ)) ^ k) := by
  simp [vfQ, mul_pow]
lemma vfv (C L M r0 ρ τ : ℝ) (k : ℕ) (a8 : 0 ≤ r0) :
    ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
        ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      = (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k := by
  have oq      :
      (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (-τ)) ^ k) :=
    vdN r0 τ k a8
  rw [oq, veW]
  ac_rfl
lemma vfd (C L r0 τ : ℝ) (k : ℕ) (a8 : 0 ≤ r0) :
    (C / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      ≤ (((C / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  rw [vdN r0 τ k a8]
  have uf : C / L ≤ C / L + 1 := by linarith
  have z3 : 0 ≤ (r0⁻¹ : ℝ) ^ τ :=
    Qm (QG.2 a8) _
  have a0   :
      (C / L) * ((r0⁻¹ : ℝ) ^ τ)
        ≤ ((C / L) + 1) * ((r0⁻¹ : ℝ) ^ τ) :=
    Qb uf z3
  have au : 0 ≤ ((2 : ℝ) ^ (-τ)) ^ k :=
    QQ (Qg (Qv (by norm_num : (0 : ℝ) < 2) _)) _
  have := Qb a0 au
  simpa [mul_assoc, mul_left_comm, mul_comm] using this
lemma vdp {C L M X T Ctrail r0 ρ τ : ℝ} {k : ℕ}
    (hL : 0 < L) (hC : 0 ≤ C) (a8 : 0 ≤ r0)
    (hX : X ≤ M * ((2 : ℝ) ^ ρ) ^ k)
    (hT : T ≤ ((C * X + Ctrail) / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :
    T ≤ (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k
        + (((Ctrail / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  have a0 : C * X ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) :=
    Qa hX hC
  have ei : C * X + Ctrail ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail :=
    QC a0 le_rfl
  have a2 :
      (C * X + Ctrail) / L ≤ (C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L :=
    Qp ei hL.le
  have n7 : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    Qg (Qv (by norm_num : (0 : ℝ) < 2) (k : ℝ))
  have dy : 0 ≤ r0 * (2 : ℝ) ^ (k : ℝ) :=
    Qk a8 n7
  have x4 : 0 ≤ ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ) :=
    Real.rpow_nonneg (QG.2 dy) τ
  have ek :=
    Qb a2 x4
  have x9      :
      ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) *
          ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
        =
        ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) := by
    let Y : ℝ := (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ
    have :
        ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) * Y
          = ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) * Y
            + ((Ctrail / L) * Y) := by
      ring
    simpa [Y]
  have kh   :
      T ≤ ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :=
    hT.trans (ek.trans_eq x9)
  have hA := Q8 (vfv C L M r0 ρ τ k a8)
  have hB := vfd Ctrail L r0 τ k a8
  exact kh.trans (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using QC hA hB)
lemma vfU (A B q qσ : ℝ) (k k0 : ℕ) :
    A * q ^ (k + k0) + B * qσ ^ (k + k0)
      = (A * q ^ k0) * q ^ k + (B * qσ ^ k0) * qσ ^ k := by
  rw [pow_add, pow_add]
  ac_rfl
end Real
end
end
section
noncomputable section
open Filter Topology Set Complex
open scoped BigOperators Topology
namespace Complex.Hadamard
open scoped Real
noncomputable def vay (f : ℂ → ℂ) (R : ℝ) : ℝ :=
  Function.locallyFinsuppWithin.vbh (MeromorphicOn.divisor f (Set.univ : Set ℂ)) R
lemma vdE {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    {R : ℝ} (hR : 1 ≤ R) :
    vay f R
      ≤ (C * (1 + |2 * R|) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) /
          Real.log 2 := by
  simpa [vay] using
    (Function.locallyFinsuppWithin.vcO
      (f := f) (ρ := ρ) (C := C) hf hC hR)
lemma vcV {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∃ r0 : ℝ, 0 < r0 ∧
      ∀ p : vab f (Set.univ : Set ℂ), r0 ≤ ‖vaa p‖ := by
  classical
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have f8 : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  have i8    : ∀ p : vab f U, f (vaa p) = 0 := by
    intro p
    set z : ℂ := vaa p
    have sk     : meromorphicOrderAt f z ≠ ⊤ := by
      have rf : AnalyticAt ℂ f z := hf.analyticAt z
      have hzA : analyticOrderAt f z ≠ ⊤ :=
        vak (f := f) (hf := hf) hnot (z := z)
      intro s2
      have hm : meromorphicOrderAt f z = (analyticOrderAt f z).map (↑) :=
        rf.meromorphicOrderAt_eq (𝕜 := ℂ)
      cases h : analyticOrderAt f z with
      | top =>
          exact hzA (by simp [h])
      | coe n =>
          have : (analyticOrderAt f z).map (↑) ≠ (⊤ : WithTop ℤ) := by
            simp [h]
          exact this (by simpa [hm] using s2)
    have ba : MeromorphicOn f U := by
      intro w hw; exact (hf.analyticAt w).meromorphicAt
    have a2 : MeromorphicOn.divisor f U z = (meromorphicOrderAt f z).untop₀ := by
      simpa [U] using (Z3 (f := f) (U := U) (z := z) ba (by aesop))
    have vm : MeromorphicOn.divisor f U z ≠ 0 := by
      have vy : z ∈ (MeromorphicOn.divisor f U).support := by
        simp [z]
      simpa [QF] using vy
    have wz    : (0 : ℤ) < (meromorphicOrderAt f z).untop₀ := by
      have a45 : 0 ≤ (meromorphicOrderAt f z).untop₀ := by
        have : 0 ≤ MeromorphicOn.divisor f U z := by
          simpa [D, U, z] using f8 z
        simpa [a2] using this
      have kw : (meromorphicOrderAt f z).untop₀ ≠ 0 := by
        simpa [a2] using vm
      exact ZT a45 (by simpa [eq_comm] using kw)
    have a4 : (0 : WithTop ℤ) < meromorphicOrderAt f z := by
      have : (0 : WithTop ℤ) < ((meromorphicOrderAt f z).untop₀ : WithTop ℤ) :=
        Wa.2 wz
      simpa [WithTop.coe_untop₀_of_ne_top sk] using this
    have am : Tendsto f (𝓝[≠] z) (𝓝 (0 : ℂ)) :=
      tendsto_zero_of_meromorphicOrderAt_pos (f := f) (x := z) a4
    have ua : ContinuousAt f z := (hf z).continuousAt
    have ru : Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
      (ua.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
    exact ZW ru am
  by_cases h0 : f 0 = 0
  · have dm  : D 0 ≠ 0 := by
      have sp : MeromorphicAt f (0 : ℂ) := (hf.analyticAt 0).meromorphicAt
      have oz      : meromorphicOrderAt f (0 : ℂ) ≠ ⊤ := by
        have q5 : analyticOrderAt f (0 : ℂ) ≠ ⊤ :=
          vak (f := f) (hf := hf) hnot (z := 0)
        intro s2
        have hm : meromorphicOrderAt f (0 : ℂ) = (analyticOrderAt f (0 : ℂ)).map (↑) :=
          (hf.analyticAt 0).meromorphicOrderAt_eq (𝕜 := ℂ)
        cases h : analyticOrderAt f (0 : ℂ) with
        | top => exact absurd h q5
        | coe n =>
            have : (analyticOrderAt f (0 : ℂ)).map (↑) ≠ (⊤ : WithTop ℤ) := by
              simp [h]
            exact this (by simpa [hm] using s2)
      have am : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have bn : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
        have : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa [h0] using bn.tendsto
        exact this.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ))
      have xa : (0 : WithTop ℤ) < meromorphicOrderAt f (0 : ℂ) :=
        (tendsto_zero_iff_meromorphicOrderAt_pos sp).1 am
      have sh : (0 : ℤ) < (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have : (0 : WithTop ℤ) < ((meromorphicOrderAt f (0 : ℂ)).untop₀ : WithTop ℤ) := by
          simpa [WithTop.coe_untop₀_of_ne_top oz] using xa
        simpa using (Wa.1 this)
      have yp    : D 0 = (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have ba : MeromorphicOn f U := by
          intro w hw; exact (hf.analyticAt w).meromorphicAt
        simpa [D, U] using
          (Z3                          (f := f) (U := U) (z := (0 : ℂ))
            ba (by aesop))
      exact by
        have : (meromorphicOrderAt f (0 : ℂ)).untop₀ ≠ 0 := QH sh
        simpa [yp] using this
    have xl : (0 : ℂ) ∈ D.support := by
      simp [QF, dm]
    have yr : IsDiscrete D.support := by
      simpa [D] using (D.discreteSupport)
    rcases Metric.exists_ball_inter_eq_singleton_of_mem_discrete yr xl with ⟨r0, a6, a8⟩
    refine ⟨r0, a6, ?_⟩
    intro p
    have hp : vaa p ∈ D.support := by
      simp [D, vbm (f := f) (U := U) p]
    have ks : vaa p ∉ Metric.ball (0 : ℂ) r0 := by
      intro i9
      have : vaa p ∈ Metric.ball (0 : ℂ) r0 ∩ D.support := ⟨i9, hp⟩
      have : vaa p ∈ ({(0 : ℂ)} : Set ℂ) := by simp [a8] at this
      have : vaa p = 0 := by simp [QS] at this
      exact (vao p) this
    have : r0 ≤ ‖vaa p‖ := by
      have : ¬ ‖vaa p‖ < r0 := by
        intro c5
        exact ks (by simpa [QT, dist_zero_right] using c5)
      exact XF this
    exact this
  · have bn : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
    have f1 : ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 := bn.eventually_ne h0
    rcases ZX.1 f1 with ⟨r0, a6, a8⟩
    refine ⟨r0, a6, ?_⟩
    intro p
    have : ¬ ‖vaa p‖ < r0 := by
      intro c5
      have qy : vaa p ∈ Metric.ball (0 : ℂ) r0 := by
        simpa [QT, dist_zero_right] using c5
      have : f (vaa p) ≠ 0 := a8 qy
      exact this (i8 p)
    exact XF this
open scoped BigOperators
lemma vdB
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 < R) :
    (Nat.card {p : vab f (Set.univ : Set ℂ) // ‖vaa p‖ ≤ R} : ℝ)
      ≤ vay f R := by
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have :
      Fintype {p : vab f U // ‖vaa p‖ ≤ R} := by
    have : Finite {p : vab f U // ‖vaa p‖ ≤ R} := by
      have : Metric.closedBall (0 : ℂ) R ⊆ U := by simp [U]
      simpa using (vaT (f := f) (U := U) (B := R) this)
    exact Fintype.ofFinite _
  have f8 : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  let SR : Finset ℂ :=
    (Function.locallyFinsuppWithin.finiteSupport (Function.locallyFinsuppWithin.toClosedBall R D)
          (isCompact_closedBall (0 : ℂ) |R|)).toFinset
  let S : Finset ℂ := SR.filter λ z : ℂ ↦ z ≠ 0
  let T : Type :=
    Σ z : S, Fin (Int.toNat (D z.1))
  let φ :
      {p : vab f U // ‖vaa p‖ ≤ R} → T := λ p ↦
    let z0 : ℂ := vaa p.1
    have fz        : z0 ∈ SR := by
      have jn : ‖z0‖ ≤ |R| := by
        have : ‖z0‖ ≤ R := p.2
        simpa [Zj hR] using this
      have cj : z0 ∈ (Function.locallyFinsuppWithin.toClosedBall R D).support := by
        have fy : z0 ∈ D.support := by
          simp [z0, D]
        exact Function.locallyFinsuppWithin.vaX
          fy jn
      exact (Set.Finite.mem_toFinset
        (Function.locallyFinsuppWithin.finiteSupport
          (Function.locallyFinsuppWithin.toClosedBall R D)
            (isCompact_closedBall (0 : ℂ) |R|))).2 cj
    have of : z0 ≠ 0 := vao p.1
    have jo : z0 ∈ S := QA.2 ⟨fz, of⟩
    ⟨⟨z0, jo⟩, by
        simpa [z0, vaa, D] using p.1.1.2⟩
  have qq : Function.Injective φ := by
    intro p q gr
    have hσ := (Sigma.mk.inj_iff).1 gr
    have cw : (φ p).1 = (φ q).1 := hσ.1
    have hz : vaa p.1 = vaa q.1 := by
      simpa [φ] using congrArg Subtype.val cw
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · exact hz
    · simpa [φ] using hσ.2
  have j7 :
      Fintype.card {p : vab f U // ‖vaa p‖ ≤ R} ≤ Fintype.card T :=
    Xu φ qq
  have qc      :
      (Fintype.card T : ℝ) =
        (S.sum λ z : ℂ ↦ (Int.toNat (D z) : ℝ)) := by
    have na   :
        Fintype.card T = ∑ z : S, Int.toNat (D z.1) := by
      have h1 :
          Fintype.card T = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1))) := by
        change Fintype.card (Sigma (λ z : S ↦ Fin (Int.toNat (D z.1))))
            = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1)))
        exact (Fintype.card_sigma (ι := S) (α := λ z : S ↦ Fin (Int.toNat (D z.1))))
      simpa using h1
    have hR :
        (Fintype.card T : ℝ) = ∑ z : S, (Int.toNat (D z.1) : ℝ) := by
      exact_mod_cast na
    have hR' :
        (Fintype.card T : ℝ) = S.attach.sum (λ z : S ↦ (Int.toNat (D z.1) : ℝ)) := by
      simpa [Finset.univ_eq_attach] using hR
    calc
      (Fintype.card T : ℝ) = S.attach.sum (λ z : S ↦ (Int.toNat (D z.1) : ℝ)) := hR'
      _ = S.sum (λ z : ℂ ↦ (Int.toNat (D z) : ℝ)) := by
            simpa using (Finset.sum_attach (s := S) (f := λ z : ℂ ↦ (Int.toNat (D z) : ℝ)))
  have gf : ∀ z ∈ S, (Int.toNat (D z) : ℝ) ≤ (D z : ℝ) := by
    intro z hz
    have n5 : 0 ≤ D z := by simpa [D] using f8 z
    have a67 : ((Int.toNat (D z) : ℕ) : ℤ) = D z := by
      simpa using (Int.toNat_of_nonneg n5)
    have a68 : (Int.toNat (D z) : ℝ) = (D z : ℝ) := by
      exact_mod_cast a67
    exact Q8 a68
  calc
    (Nat.card {p : vab f U // ‖vaa p‖ ≤ R} : ℝ)
        = (Fintype.card {p : vab f U // ‖vaa p‖ ≤ R} : ℝ) := by
          simp [X8]
    _ ≤ (Fintype.card T : ℝ) := by exact_mod_cast j7
    _ = S.sum (λ z : ℂ ↦ (Int.toNat (D z) : ℝ)) := qc
    _ ≤ S.sum (λ z : ℂ ↦ (D z : ℝ)) := by
      refine Qt ?_
      intro z hz
      exact gf z hz
    _ = vay f R := by
      rfl
lemma vbZ
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set (vab f (Set.univ : Set ℂ))} [Fintype s]
    {R : ℝ} (hR : 0 < R) (hs : ∀ p : s, ‖vaa p.1‖ ≤ R) :
    (Fintype.card s : ℝ) ≤ vay f R := by
  let Aball : Type :=
    {p : vab f (Set.univ : Set ℂ) // ‖vaa p‖ ≤ R}
  have : Fintype Aball := by
    have : Finite Aball := by
      have : Metric.closedBall (0 : ℂ) R ⊆ (Set.univ : Set ℂ) := by simp
      simpa [Aball] using
        (vaT (f := f) (U := (Set.univ : Set ℂ))
          (B := R) this)
    exact Fintype.ofFinite _
  have a42 : Function.Injective (λ p : s ↦ (⟨p.1, hs p⟩ : Aball)) := by
    intro p q gr
    apply Subtype.ext
    exact congrArg (λ x : Aball ↦ x.1) gr
  have j7 : Fintype.card s ≤ Fintype.card Aball :=
    Xu _ a42
  have vr : (Nat.card Aball : ℝ) ≤ vay f R := by
    simpa [Aball] using vdB (f := f) hf hR
  calc
    (Fintype.card s : ℝ) ≤ (Fintype.card Aball : ℝ) := by exact_mod_cast j7
    _ = (Nat.card Aball : ℝ) := by simp [X8]
    _ ≤ vay f R := vr
lemma vbn
    {f : ℂ → ℂ} {r0 : ℝ}
    (a6 : 0 < r0)
    (a8 : ∀ p : vab f (Set.univ : Set ℂ), r0 ≤ ‖vaa p‖)
    {k : ℕ} {p : vab f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊ = k) :
    ‖vaa p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  exact Real.vfS (r0 := r0) (x := ‖vaa p‖)
    a6 (a8 p) hp
lemma vcK
    {f : ℂ → ℂ} {r0 : ℝ}
    (a6 : 0 < r0)
    (a8 : ∀ p : vab f (Set.univ : Set ℂ), r0 ≤ ‖vaa p‖)
    {k : ℕ} {p : vab f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ ‖vaa p‖ := by
  exact Real.vfO (r0 := r0) (x := ‖vaa p‖)
    a6 (a8 p) hp
lemma vbB
    {f : ℂ → ℂ} {r0 : ℝ}
    (a6 : 0 < r0)
    (a8 : ∀ p : vab f (Set.univ : Set ℂ), r0 ≤ ‖vaa p‖)
    (k : ℕ) :
    ({p : vab f (Set.univ : Set ℂ) |
      ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊ = k} : Set _).Finite := by
  have d2   :
      {p : vab f (Set.univ : Set ℂ) |
        ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊ = k} ⊆
        {p : vab f (Set.univ : Set ℂ) |
          ‖vaa p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} := by
    intro p hp
    exact vbn a6 a8 hp
  have h8   :
      ({p : vab f (Set.univ : Set ℂ) |
        ‖vaa p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} : Set _).Finite := by
    have :
        Metric.closedBall (0 : ℂ) (r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) ⊆
          (Set.univ : Set ℂ) := by
      simp
    simpa using
      (vat (f := f) (U := (Set.univ : Set ℂ))
        (B := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) this)
  exact h8.subset d2
lemma vbg
    {f : ℂ → ℂ} {ρ τ r0 Cgrow : ℝ}
    (hρ : 0 ≤ ρ) (z9 : 0 < τ) (hf : Differentiable ℂ f)
    (n6 : 0 < Cgrow)
    (cf : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ Cgrow * (1 + ‖z‖) ^ ρ)
    (a6 : 0 < r0)
    (a8  : ∀ p : vab f (Set.univ : Set ℂ),
      r0 ≤ ‖vaa p‖)
    (k : ℕ) (y6 : 1 ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) :
    let kfun : vab f (Set.univ : Set ℂ) → ℕ :=
      λ p ↦ ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊
    let S : Set (vab f (Set.univ : Set ℂ)) := {p | kfun p = k}
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    (∑' p : S, ‖vaa p.1‖⁻¹ ^ τ) ≤ A * q ^ k + B * qσ ^ k := by
  classical
  intro kfun S Ctrail A B q qσ
  let rk : ℝ := r0 * (2 : ℝ) ^ (k : ℝ)
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have cz : 0 < rk := XD a6 (Qv (by norm_num) _)
  have a19 : 0 ≤ rk := Qg cz
  have : Finite S := by
    simpa [S, kfun] using (vbB
      (f := f) a6 a8 k).to_subtype
  have : Fintype S := Fintype.ofFinite S
  have mb : ∀ p : S, ‖vaa p.1‖ ≤ Rk := by
    intro p
    have ib : kfun p.1 = k := p.2
    simpa [Rk, kfun] using
      vbn (f := f) a6 a8 ib
  have mc : ∀ p : S, rk ≤ ‖vaa p.1‖ := by
    intro p
    have ib : kfun p.1 = k := p.2
    simpa [rk, kfun] using
      vcK (f := f) a6 a8 ib
  have s1       :
      (∑' p : S, ‖vaa p.1‖⁻¹ ^ τ)
        ≤ (Fintype.card S : ℝ) * (rk⁻¹ ^ τ) := by
    exact Real.vdg
      (a := λ p : S ↦ ‖vaa p.1‖)
      cz z9 (λ _ ↦ norm_nonneg _) mc
  have u8              :
      vay f Rk
        ≤ (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) := by
    simpa [Ctrail, Rk] using
      (vdE (f := f) (ρ := ρ) (C := Cgrow) hf cf
        (R := Rk) y6)
  have z4 :
      (Fintype.card S : ℝ) ≤ vay f Rk := by
    have qf : 0 < Rk := Qf (by norm_num) y6
    exact vbZ (f := f) hf qf mb
  have rr     :
      (∑' p : S, ‖vaa p.1‖⁻¹ ^ τ)
        ≤ ((Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2)) * (rk⁻¹ ^ τ) := by
    have v4              :
        (Fintype.card S : ℝ) ≤
          (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) :=
      Qc z4 u8
    exact Qc s1 <|
      Qb v4 (Qm (QG.2 a19) τ)
  have ee :
      (1 + |2 * Rk|) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
    simpa [Rk] using
      Real.vcZ (r0 := r0) (ρ := ρ) k a6 hρ
  have s3 : 0 < Real.log 2 := Wg (by norm_num : (1 : ℝ) < 2)
  simpa [A, B, q, qσ, rk, Ctrail, mul_assoc, mul_left_comm, mul_comm] using
    Real.vdp
      (C := Cgrow) (L := Real.log 2) (M := (1 + 4 * r0) ^ ρ)
      (X := (1 + |2 * Rk|) ^ ρ)
      (T := ∑' p : S, ‖vaa p.1‖⁻¹ ^ τ)
      (Ctrail := Ctrail) (r0 := r0) (ρ := ρ) (τ := τ) (k := k)
      s3 n6.le a6.le ee
      (by simpa [rk] using rr)
theorem vaE {f : ℂ → ℂ} {ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (b6 : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ τ) := by
  rcases b6 with ⟨Cgrow, n6, cf⟩
  have z9 : 0 < τ := Q2 hρ hτ
  rcases vcV (f := f) hf hnot with ⟨r0, a6, a8⟩
  have k5 : (r0 : ℝ) ≠ 0 := QH a6
  let kfun : vab f (Set.univ : Set ℂ) → ℕ :=
    λ p ↦ ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊
  let S : ℕ → Set (vab f (Set.univ : Set ℂ)) :=
    λ k ↦ {p | kfun p = k}
  have hS : ∀ p : vab f (Set.univ : Set ℂ), ∃! k : ℕ, p ∈ S k := by
    intro p
    refine ⟨kfun p, ?_, ?_⟩
    · simp [S]
    · intro k hk
      simpa [S] using hk.symm
  have b3 : 0 ≤ λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ τ := by
    intro p
    exact Qm (QG.2 (norm_nonneg _)) _
  have bv           : ∀ k : ℕ, Summable λ p : S k ↦ ‖vaa p.1‖⁻¹ ^ τ := by
    intro k
    have : Finite (S k) := by
      simpa [S, kfun] using (vbB
        (f := f) a6 a8 k).to_subtype
    exact Summable.of_finite
  have u4              :
      Summable λ k : ℕ ↦ ∑' p : S k, ‖vaa p.1‖⁻¹ ^ τ := by
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    have gp : 0 ≤ q := Qg (Qv (by norm_num : (0 : ℝ) < 2) _)
    have gq : q < 1 :=
      Xe                                (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (sub_neg.2 hτ)
    have ec : 0 ≤ qσ := Qg (Qv (by norm_num : (0 : ℝ) < 2) _)
    have ed : qσ < 1 :=
      Xe                                (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (by simpa using (neg_neg_of_pos z9))
    have pg : Summable (λ k : ℕ ↦ q ^ k) :=
      Zc gp gq
    have me : Summable (λ k : ℕ ↦ qσ ^ k) :=
      Zc ec ed
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    rcases Real.vgu (1 / r0) with ⟨k0, db⟩
    let A0 : ℝ := A * q ^ k0
    let B0 : ℝ := B * qσ ^ k0
    have sr : Summable (λ k : ℕ ↦ A0 * q ^ k + B0 * qσ ^ k) :=
      (pg.mul_left A0).add (me.mul_left B0)
    have m3                    :
        Summable λ k : ℕ ↦ ∑' p : S (k + k0), ‖vaa p.1‖⁻¹ ^ τ := by
      refine sr.of_nonneg_of_le
        (λ   k ↦  by
          have : ∀ p : S (k + k0), 0 ≤ ‖vaa p.1‖⁻¹ ^ τ := by
            intro p; exact Qm (QG.2 (norm_nonneg _)) _
          exact Zb this)
        (λ   k ↦  by
          let kk : ℕ := k + k0
          let Rk : ℝ := r0 * (2 : ℝ) ^ ((kk : ℝ) + 1)
          have fo : (1 : ℝ) ≤ Rk := by
            have sz : k0 ≤ kk + 1 := by
              simp [kk, Nat.add_assoc, Nat.add_comm]
            simpa [Rk] using
              Real.vcN a6 db sz
          have d9    :
              (∑' p : S kk, ‖vaa p.1‖⁻¹ ^ τ) ≤ A * q ^ kk + B * qσ ^ kk := by
            simpa [S, kfun, Ctrail, A, B, q, qσ] using
              vbg
                (f := f) (ρ := ρ) (τ := τ) hρ z9 hf n6 cf a6 a8 kk fo
          have : A * q ^ kk + B * qσ ^ kk = A0 * q ^ k + B0 * qσ ^ k := by
            simpa [A0, B0, kk] using Real.vfU A B q qσ k k0
          simpa [kk] using (d9.trans_eq this)
        )
    exact (Zg k0).1 m3
  have eh    :=
    (summable_partition (f := λ p : vab f (Set.univ : Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ τ) b3 (s := S) hS)
  exact (eh.2 ⟨bv, u4⟩)
theorem vaZ {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (b6 : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  have hτ : ρ < (Nat.floor ρ + 1 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Zl (a := ρ))
  have hs :=
    vaE (f := f) (ρ := ρ)
      (τ := (Nat.floor ρ + 1 : ℝ)) hρ hτ hf hnot b6
  exact hs.congr λ p ↦ by
    have b9 : ((Nat.floor ρ : ℝ) + 1) = ((Nat.floor ρ + 1 : ℕ) : ℝ) := by
      norm_num
    rw [b9, Real.rpow_natCast]
end Complex.Hadamard
end
end
section
namespace Complex
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem vcE {f : ℂ → F} {r C : ℝ} {z : ℂ}
    (hd : Differentiable ℂ f) (hrpos : 0 < r)
    (hz : z ∈ Metric.ball (0 : ℂ) r) (oo : ∀ u : ℂ, ‖u‖ = r → ‖f u‖ ≤ C) :
    ‖f z‖ ≤ C := by
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  have tm     : ∀ u ∈ frontier U, ‖f u‖ ≤ C := by
    intro u hu
    have hur : ‖u‖ = r := by
      have pl : frontier (Metric.ball (0 : ℂ) r) = Metric.sphere (0 : ℂ) r := by
        simpa using (frontier_ball (x := (0 : ℂ)) (r := r) (QH hrpos))
      have : u ∈ Metric.sphere (0 : ℂ) r := by simpa [U, pl] using hu
      simpa [X4, dist_zero_right] using this
    exact oo u hur
  exact norm_le_of_forall_mem_frontier_norm_le (f := f) (U := U) Metric.isBounded_ball
    hd.diffContOnCl tm (subset_closure hz)
end Complex
end
section
namespace Complex
namespace CartanBound
open Real MeasureTheory intervalIntegral
open scoped Topology ENNReal
private lemma vfN {x : ℝ} (hx : 0 < x) (a11 : x ≤ 1) :
    -Real.log x ≤ Real.sqrt (2 / x) := by
  have a1 : 0 ≤ x := Qg hx
  have ht : 0 ≤ -Real.log x := by
    have : Real.log x ≤ 0 := Real.log_nonpos a1 a11
    linarith
  have o6                 : ∀ {t : ℝ}, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    let g : ℝ → ℝ := λ u ↦ Real.exp u - u ^ 2 / 2
    have pk : ContinuousOn g (Set.Ici (0 : ℝ)) := by
      have : Continuous g := by fun_prop
      simpa using this.continuousOn
    have pj : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := by
      intro u hu
      have : DifferentiableAt ℝ g u := by fun_prop
      exact this.differentiableWithinAt
    have fa         : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g u := by
      intro u hu
      have i2 : 0 < u := by simpa [interior_Ici] using hu
      have j6 : deriv g u = Real.exp u - u := by
        have nd : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
        have ef : HasDerivAt (λ z : ℝ ↦ z ^ 2) (2 * u) u := by
          simpa using! ((hasDerivAt_id u).pow 2)
        have gt : HasDerivAt (λ z : ℝ ↦ z ^ 2 / 2) u u := by
          simpa using (ef.div_const (2 : ℝ))
        have hG : HasDerivAt g (Real.exp u - u) u := by
          simpa [g] using! nd.sub gt
        exact hG.deriv
      have wk : u ≤ Real.exp u := by
        have h1 : u + 1 ≤ Real.exp u := QN u
        exact (Qc (Qr (by norm_num)) h1)
      have : 0 ≤ Real.exp u - u := QX.2 wk
      simpa [j6] using this
    have ph : MonotoneOn g (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (D := Set.Ici (0 : ℝ)) (hD := convex_Ici 0)
        pk pj fa
    have r7 : g 0 = 1 := by simp [g]
    have a3 : g 0 ≤ g t := ph (by simp) (by simpa [Set.mem_Ici] using ht) ht
    have : (1 : ℝ) ≤ Real.exp t - t ^ 2 / 2 := by simpa [g, r7] using a3
    linarith
  have d9 : (-Real.log x) ^ 2 / 2 ≤ Real.exp (-Real.log x) := o6 ht
  have s8 : Real.exp (-Real.log x) = x⁻¹ := by simp [Real.exp_neg, Zs hx]
  have a15 : (-Real.log x) ^ 2 ≤ 2 * Real.exp (-Real.log x) := by nlinarith [d9]
  have a16 : (-Real.log x) ^ 2 ≤ 2 / x := by simpa [s8, div_eq_mul_inv, mul_assoc] using a15
  have hy : 0 ≤ 2 / x := QB (by norm_num) (Qg hx)
  exact (Real.le_sqrt ht hy).2 a16
lemma vds {t : ℝ} :
    Real.posLog (1 / |1 - t|) ≤ Real.sqrt (2 / |1 - t|) := by
  by_cases ht : |1 - t| ≤ 1
  · by_cases h0 : |1 - t| = 0
    · have : t = 1 := by
        have : 1 - t = 0 := by simpa [abs_eq_zero] using h0
        linarith
      subst this
      simp
    · have a4 : 0 < |1 - t| := ZT (Z6 _) (Ne.symm h0)
      have a3 : -Real.log |1 - t| ≤ Real.sqrt (2 / |1 - t|) :=
        vfN (x := |1 - t|) a4 ht
      have b2 : Real.log (1 / |1 - t|) = -Real.log |1 - t| := by simp [XH]
      have b3 : 0 ≤ Real.log (1 / |1 - t|) := by
        exact Qs ((Xy a4).2 ht)
      have w9 : Real.posLog (1 / |1 - t|) = Real.log (1 / |1 - t|) :=
        ZK b3
      calc
        Real.posLog (1 / |1 - t|) = Real.log (1 / |1 - t|) := w9
        _ = -Real.log |1 - t| := b2
        _ ≤ Real.sqrt (2 / |1 - t|) := a3
  · have c5 : 1 < |1 - t| := QU ht
    have a38 : Real.log (1 / |1 - t|) ≤ 0 := by
      have a4 : 0 < |1 - t| := Xz (by norm_num) c5
      have : (1 / |1 - t| : ℝ) ≤ 1 := (Zi a4).2 (Qg c5)
      exact Qc (Ql (by positivity) this) (by simp)
    have w9 : Real.posLog (1 / |1 - t|) = 0 := Zx a38
    have a20 : 0 ≤ Real.sqrt (2 / |1 - t|) := by
      exact Zv _
    rw [w9]
    exact a20
noncomputable def φ (t : ℝ) : ℝ :=
  log⁺ (1 / |1 - t|)
lemma vgh : Measurable φ := by
  unfold φ
  simpa [Real.posLog_def, Real.posLog] using
    (by fun_prop : Measurable λ t : ℝ ↦ max 0 (Real.log (1 / |1 - t|)))
lemma vfp {t : ℝ} (ht : t ≤ (1 / 2 : ℝ)) : φ t ≤ Real.log 2 := by
  have b3 : 0 ≤ (1 - t : ℝ) := by linarith
  have t0 : (1 / 2 : ℝ) ≤ |1 - t| := by
    have : (1 / 2 : ℝ) ≤ (1 - t : ℝ) := by linarith
    simpa [Q4 b3] using this
  have fb : (1 / |1 - t| : ℝ) ≤ 2 := by
    have md : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have := Qy md t0
    simpa [one_div, div_eq_mul_inv] using this
  have ow : log⁺ (1 / |1 - t|) ≤ log⁺ (2 : ℝ) :=
    Real.posLog_le_posLog (by positivity) fb
  have h9 : (1 : ℝ) ≤ |(2 : ℝ)| := by
    simp
  have kj : (log⁺ (2 : ℝ)) = Real.log 2 := by
    simpa using (Real.posLog_eq_log h9)
  simpa [φ, kj] using ow
lemma veg {t : ℝ} (ht : (1 : ℝ) ≤ |1 - t|) : φ t = 0 := by
  have a4 : 0 < |1 - t| := Qf (by norm_num) ht
  have fb : (1 / |1 - t| : ℝ) ≤ 1 := (Zi a4).2 ht
  have h9 : |(1 / |1 - t| : ℝ)| ≤ 1 := by
    have b3 : 0 ≤ (1 / |1 - t| : ℝ) := by positivity
    simpa [Q4 b3] using fb
  have : log⁺ (1 / |1 - t|) = 0 := (Real.posLog_eq_zero_iff _).2 h9
  simpa [φ] using this
lemma viw (t : ℝ) : 0 ≤ φ t := by
  simpa [φ] using (Real.posLog_nonneg (x := (1 / |1 - t|)))
lemma vhS (t : ℝ) : φ t ≤ Real.sqrt (2 / |1 - t|) := by
  simpa [φ, Real.posLog] using
    vds (t := t)
lemma vbE {A B : ℝ} (oa : A ≤ B) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) (h : ∀ t ∈ Set.Icc A B, φ t ≤ g t) :
    (λ t : ℝ ↦ ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A B))] λ t ↦ ‖g t‖ := by
  refine
    X5 (μ := (volume : MeasureTheory.Measure ℝ))
    (s := Set.uIoc A B)
      (by simpa using (measurableSet_uIoc : MeasurableSet (Set.uIoc A B))) ?_
  intro t ht
  have aa : t ∈ Set.Ioc A B := by
    simpa [Set.uIoc_of_le oa] using ht
  have wn : t ∈ Set.Icc A B := ⟨Qg aa.1, aa.2⟩
  have a3 : φ t ≤ g t := h t wn
  have qr : 0 ≤ φ t := viw t
  have r7 : 0 ≤ g t := hg t
  simpa [Real.norm_eq_abs, Q4 qr, Q4 r7] using a3
lemma vev {u a : ℂ} {r : ℝ}
    (hur : ‖u‖ = r) (ha : a ≠ 0) (hr : r ≠ ‖a‖) :
    Real.log ‖(1 : ℂ) - u / a‖ ≥ -φ (r / ‖a‖) := by
  have q7 : 0 < ‖a‖ := Qi.2 ha
  have kv : ‖(1 : ℂ) - u / a‖ = ‖a - u‖ / ‖a‖ := by
    have : (1 : ℂ) - u / a = (a - u) / a := by
      field_simp [ha]
    calc
      ‖(1 : ℂ) - u / a‖ = ‖(a - u) / a‖ := by simp [this]
      _ = ‖a - u‖ / ‖a‖ := by simp
  have a21 : |‖a‖ - ‖u‖| ≤ ‖a - u‖ := by
    simpa using (abs_norm_sub_norm_le a u)
  have a2 : |‖a‖ - ‖u‖| / ‖a‖ ≤ ‖a - u‖ / ‖a‖ :=
    Qp a21 (Qg q7)
  have h9 : |1 - (r / ‖a‖)| = |‖a‖ - ‖u‖| / ‖a‖ := by
    have hu : ‖u‖ = r := hur
    have f4 : (‖a‖ : ℝ) ≠ 0 := q7.ne'
    have h1 : (1 : ℝ) - (r / ‖a‖) = (‖a‖ - r) / ‖a‖ := by
      field_simp [f4]
    calc
      |1 - (r / ‖a‖)| = |(‖a‖ - r) / ‖a‖| := by simp [h1]
      _ = |‖a‖ - r| / ‖a‖ := by simp [abs_div, Zj q7]
      _ = |‖a‖ - ‖u‖| / ‖a‖ := by simp [hu]
  have ku : |1 - (r / ‖a‖)| ≤ ‖(1 : ℂ) - u / a‖ := by
    have : |1 - (r / ‖a‖)| ≤ ‖a - u‖ / ‖a‖ := by
      rw [h9]
      exact a2
    rwa [kv]
  have a1  : 0 < |1 - (r / ‖a‖)| := by
    have : (1 - (r / ‖a‖) : ℝ) ≠ 0 := by
      intro h0
      have : r = ‖a‖ := by
        have : r / ‖a‖ = (1 : ℝ) := by linarith
        simpa using (div_eq_iff q7.ne').1 this
      exact hr this
    have : |1 - (r / ‖a‖)| ≠ 0 := by
      simpa [abs_eq_zero] using this
    exact ZT (Z6 _) (Ne.symm this)
  have xq :
      Real.log |1 - (r / ‖a‖)| ≥ -φ (r / ‖a‖) := by
    have := Real.vgo (x := |1 - (r / ‖a‖)|)
    simpa [φ, one_div, inv_inv, abs_sub_comm, sub_eq_add_neg] using this
  have gz :
      Real.log |1 - (r / ‖a‖)| ≤ Real.log ‖(1 : ℂ) - u / a‖ :=
    Ql (by positivity) ku
  linarith [gz, xq]
noncomputable def K : ℝ :=
  ∫ (t : ℝ) in (1 / 4 : ℝ)..(4 : ℝ), Real.sqrt (2 / |1 - t|) ∂volume
lemma vhC : 0 ≤ K := by
  have a3 : (1 / 4 : ℝ) ≤ (4 : ℝ) := by norm_num
  have y4 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (4 : ℝ), 0 ≤ Real.sqrt (2 / |1 - t|) := by
    intro _t _ht
    exact Zv _
  simpa [K] using (intervalIntegral.integral_nonneg
    (μ := (volume : MeasureTheory.Measure ℝ)) a3 y4)
noncomputable def Cφ : ℝ :=
  Real.log 2 + 4 * K + 1
lemma vij : 0 < Cφ := by
  have b2 : 0 < Real.log 2 := by
    simpa using Wg (by norm_num : (1 : ℝ) < 2)
  have hK : 0 ≤ K := vhC
  have : 0 < Real.log 2 + 4 * K := by nlinarith
  have : 0 < Real.log 2 + 4 * K + 1 := by linarith
  simpa [Cφ] using this
lemma vbd :
    IntervalIntegrable
      (λ t : ℝ ↦ Real.sqrt (2 / |1 - t|))
      volume (1 / 4 : ℝ) (4 : ℝ) := by
  let f : ℝ → ℝ := λ u ↦ Real.sqrt (2 / |u|)
  have i6  : IntervalIntegrable f volume (0 : ℝ) (3 : ℝ) := by
    have a7   :
        IntervalIntegrable (λ u : ℝ ↦ u ^ (- (2⁻¹ : ℝ))) volume (0 : ℝ) (3 : ℝ) := by
      simpa using
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (3 : ℝ))
          (r := (- (2⁻¹ : ℝ))) (by linarith : (-1 : ℝ) < - (2⁻¹ : ℝ)))
    have ef :
        IntervalIntegrable (λ u : ℝ ↦ Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) volume (0 : ℝ) (3 : ℝ) :=
      a7.const_mul (Real.sqrt 2)
    have b7  :
        Set.EqOn f (λ u : ℝ ↦ Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) (Set.uIoc (0 : ℝ) (3 : ℝ)) := by
      intro u hu
      have f0 : u ∈ Set.Ioc (0 : ℝ) (3 : ℝ) := by
        simpa [Set.uIoc_of_le (show (0 : ℝ) ≤ 3 by norm_num)] using hu
      have i2 : 0 < u := f0.1
      have rp : 0 ≤ u := Qg i2
      have h9 : |u| = u := Q4 rp
      have : f u = Real.sqrt (2 / u) := by simp [f, h9]
      calc
        f u = Real.sqrt (2 / u) := this
        _ = Real.sqrt 2 / Real.sqrt u := by simp
        _ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by simp [div_eq_mul_inv]
        _ = Real.sqrt 2 * (u ^ (2⁻¹ : ℝ))⁻¹ := by simp [Real.sqrt_eq_rpow]
        _ = Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ)) := by
              have h : (u ^ (2⁻¹ : ℝ))⁻¹ = u ^ (- (2⁻¹ : ℝ)) := by
                simpa using (Z0 rp (2⁻¹ : ℝ)).symm
              simp [h]
    exact
      (IntervalIntegrable.congr (a := (0 : ℝ)) (b := (3 : ℝ))
          (μ := (volume : MeasureTheory.Measure ℝ))
          (f := λ u : ℝ ↦ Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) (g := f) b7.symm)
        ef
  have a51  : IntervalIntegrable f volume (0 : ℝ) (3 / 4 : ℝ) :=
    i6.mono_set  (by
      intro u hu
      have d2 : Set.uIcc (0 : ℝ) (3 / 4 : ℝ) ⊆ Set.uIcc (0 : ℝ) (3 : ℝ) := by
        refine Set.uIcc_subset_uIcc ?_ ?_
        · simp
        · have h0 : (0 : ℝ) ≤ (3 / 4 : ℝ) := by nlinarith
          have h1 : (3 / 4 : ℝ) ≤ (3 : ℝ) := by nlinarith
          exact (Set.mem_uIcc).2 (Or.inl ⟨h0, h1⟩)
      exact d2 hu)
  have ex    :
      IntervalIntegrable (λ t : ℝ ↦ Real.sqrt (2 / |1 - t|)) volume (1 / 4 : ℝ) (1 : ℝ) := by
    have ju :
        IntervalIntegrable (λ t : ℝ ↦ f (1 - t)) volume (1 : ℝ) ((1 : ℝ) - (3 / 4 : ℝ)) := by
      simpa using (a51.comp_sub_left (c := (1 : ℝ)))
    have dt :
        IntervalIntegrable (λ t : ℝ ↦ f (1 - t)) volume ((1 : ℝ) - (3 / 4 : ℝ)) (1 : ℝ) :=
      ju.symm
    have d2 : ((1 : ℝ) - (3 / 4 : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have rt : IntervalIntegrable (λ t : ℝ ↦ f (1 - t)) volume (1 / 4 : ℝ) (1 : ℝ) := by
      simpa [d2] using dt
    simpa [f] using rt
  have ao     :
      IntervalIntegrable (λ t : ℝ ↦ Real.sqrt (2 / |1 - t|)) volume (1 : ℝ) (4 : ℝ) := by
    have ju :
        IntervalIntegrable (λ t : ℝ ↦ f (t - 1)) volume (1 : ℝ) ((3 : ℝ) + (1 : ℝ)) := by
      simpa using (i6.comp_sub_right (c := (1 : ℝ)))
    have d2 : ((3 : ℝ) + (1 : ℝ)) = (4 : ℝ) := by norm_num
    have dt : IntervalIntegrable (λ t : ℝ ↦ f (t - 1)) volume (1 : ℝ) (4 : ℝ) := by
      simpa [d2] using ju
    have p1     :
        Set.EqOn (λ t : ℝ ↦ f (t - 1)) (λ t : ℝ ↦ Real.sqrt (2 / |1 - t|))
          (Set.uIoc (1 : ℝ) (4 : ℝ)) := by
      intro t _ht
      simp [f, abs_sub_comm]
    exact
      (IntervalIntegrable.congr (a := (1 : ℝ)) (b := (4 : ℝ))
          (μ := (volume : MeasureTheory.Measure ℝ))
          (f := λ t : ℝ ↦ f (t - 1)) (g := λ t : ℝ ↦ Real.sqrt (2 / |1 - t|)) p1)
        dt
  exact ex.trans ao
lemma vby {A t : ℝ} (hA : A ≤ (1 / 4 : ℝ))
    (ht : t ∈ Set.Icc A (2 * A)) :
    φ t ≤ Real.log 2 := by
  have wm : t ≤ (1 / 2 : ℝ) := by
    exact ht.2.trans (by nlinarith [hA])
  exact vfp wm
lemma vet {t : ℝ} (ht : (2 : ℝ) ≤ t) : φ t = 0 := by
  have t0 : (1 : ℝ) ≤ |1 - t| := by
    have : (1 : ℝ) ≤ t - 1 := by linarith
    have : (1 : ℝ) ≤ |t - 1| := by
      simpa [Q4 (by linarith : 0 ≤ t - 1)] using this
    simpa [abs_sub_comm] using this
  exact veg t0
lemma vbR {A : ℝ} (q5 : 0 ≤ A)
    (hA : A ≤ (1 / 4 : ℝ)) :
    IntervalIntegrable φ volume A (2 * A) := by
  have e8 : A ≤ 2 * A := by nlinarith
  have c1 : IntervalIntegrable (λ _ : ℝ ↦ (Real.log 2 : ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  have ep :
      AEStronglyMeasurable (λ t : ℝ ↦ φ t) (volume.restrict (Set.uIoc A (2 * A))) :=
    (vgh.aestronglyMeasurable : _)
  have s9   :
      (λ   t : ℝ ↦  ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A (2 * A)))]
        λ _ ↦ ‖(Real.log 2 : ℝ)‖ := by
    refine vbE (A := A) (B := 2 * A) e8
      (g := λ _ ↦ (Real.log 2 : ℝ)) (hg := λ _ ↦ ?_) ?_
    · simpa using (Qs (by norm_num : (1 : ℝ) ≤ 2))
    · intro t ht
      exact vby hA ht
  exact Xv c1 ep s9
lemma vdR {A : ℝ} (hA : (2 : ℝ) ≤ A) :
    IntervalIntegrable φ volume A (2 * A) := by
  have e8 : A ≤ 2 * A := by nlinarith
  have b7 : Set.EqOn (λ t : ℝ ↦ φ t) (λ _ ↦ (0 : ℝ)) (Set.uIoc A (2 * A)) := by
    intro t ht
    have aa : t ∈ Set.Ioc A (2 * A) := by
      simpa [Set.uIoc_of_le e8] using ht
    exact vet (Qc hA (Qg aa.1))
  have hz : IntervalIntegrable (λ _ : ℝ ↦ (0 : ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  exact (IntervalIntegrable.congr (a := A) (b := (2 * A))
    (μ := (volume : MeasureTheory.Measure ℝ))
    (f := λ _ ↦ (0 : ℝ)) (g := λ t ↦ φ t) (by
      intro t ht
      simpa using (b7 (x := t) ht).symm)) hz
lemma vaQ {A : ℝ}
    (a9 : (1 / 4 : ℝ) ≤ A) (c6 : A ≤ (2 : ℝ)) :
    IntervalIntegrable (λ t : ℝ ↦ Real.sqrt (2 / |1 - t|)) volume A (2 * A) := by
  have o5        :
      IntervalIntegrable (λ t : ℝ ↦ Real.sqrt (2 / |1 - t|))
        (volume : MeasureTheory.Measure ℝ) (1 / 4 : ℝ) (4 : ℝ) :=
    vbd
  refine o5.mono_set ?_
  refine Set.uIcc_subset_uIcc ?_ ?_
  · exact (Set.mem_uIcc).2 (Or.inl ⟨a9, by nlinarith [c6]⟩)
  · exact (Set.mem_uIcc).2 (Or.inl ⟨by nlinarith [a9], by nlinarith [c6]⟩)
lemma vbI {A : ℝ}
    (a9 : (1 / 4 : ℝ) ≤ A) (c6 : A ≤ (2 : ℝ)) :
    IntervalIntegrable φ volume A (2 * A) := by
  have e8 : A ≤ 2 * A := by nlinarith [a9]
  have dw :
      IntervalIntegrable (λ t : ℝ ↦ Real.sqrt (2 / |1 - t|)) volume A (2 * A) :=
    vaQ a9 c6
  have ep :
      AEStronglyMeasurable (λ t : ℝ ↦ φ t) (volume.restrict (Set.uIoc A (2 * A))) :=
    (vgh.aestronglyMeasurable : _)
  have s9   :
      (λ   t : ℝ ↦  ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A (2 * A)))]
        λ t ↦ ‖Real.sqrt (2 / |1 - t|)‖ := by
    refine vbE (A := A) (B := 2 * A) e8
      (g := λ t ↦ Real.sqrt (2 / |1 - t|)) (hg := λ _ ↦ Zv _) ?_
    intro t _ht
    exact vhS t
  exact Xv dw ep s9
lemma veI {A : ℝ} (hA : 0 ≤ A) :
    IntervalIntegrable φ volume A (2 * A) := by
  by_cases q5 : A = 0
  · subst q5
    simp
  cases Zn A (1 / 4 : ℝ) with
  | inl j2 =>
      exact vbR hA j2
  | inr m0          =>
      cases Zn (2 : ℝ) A with
      | inl mq =>
          exact vdR mq
      | inr q4 =>
          exact vbI m0 q4
lemma vdl {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    IntervalIntegrable (λ r : ℝ ↦ φ (r / a)) volume R (2 * R) := by
  have f4 : a ≠ 0 := QH ha
  have fp : 0 ≤ R / a := by
    exact QB hR (Qg ha)
  have hφ : IntervalIntegrable φ volume (R / a) (2 * (R / a)) :=
    veI (A := (R / a)) fp
  have := (hφ.comp_mul_right (c := (a⁻¹ : ℝ)))
  have rn : a * (R * (a⁻¹ * 2)) = (2 * R) := by
    field_simp [f4]
  simpa [div_eq_mul_inv, f4, rn, mul_assoc, mul_left_comm, mul_comm] using this
lemma vin : Real.log 2 ≤ Cφ := by
  dsimp [Cφ]
  have hK : 0 ≤ K := vhC
  linarith [hK]
lemma vfq : (4 * K + 1 : ℝ) ≤ Cφ := by
  dsimp [Cφ]
  have k9 : 0 ≤ Real.log 2 := Qs (by norm_num)
  linarith [k9]
lemma veF {A : ℝ} (q5 : 0 ≤ A) (hA : A ≤ (1 / 4 : ℝ)) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  have e8 : A ≤ 2 * A := by nlinarith
  have ag : IntervalIntegrable φ volume A (2 * A) :=
    vbR q5 hA
  have c1 : IntervalIntegrable (λ _ : ℝ ↦ (Real.log 2 : ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  have x2      :
      (∫ (t : ℝ) in A..(2 * A), φ t ∂volume)
        ≤ ∫ (t : ℝ) in A..(2 * A), (Real.log 2 : ℝ) ∂volume := by
    refine intervalIntegral.integral_mono_on (μ := (volume : MeasureTheory.Measure ℝ))
      e8 ag c1 ?_
    intro t ht
    exact vby hA ht
  have my :
      (∫ (t : ℝ) in A..(2 * A), (Real.log 2 : ℝ) ∂volume) = A * Real.log 2 := by
    simp [QY, sub_eq_add_neg, add_assoc, two_mul]
  have v3 : A * Real.log 2 ≤ Cφ * A := by
    have := Qa vin q5
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  exact Qc (by simpa [my] using x2) v3
lemma veE {A : ℝ} (hA : (2 : ℝ) ≤ A) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  have e8 : A ≤ 2 * A := by nlinarith
  have qr : Set.EqOn (λ t : ℝ ↦ φ t) (λ _ ↦ (0 : ℝ)) (Set.uIcc A (2 * A)) := by
    intro t ht
    have rx : t ∈ Set.Icc A (2 * A) := by
      simpa [Set.uIcc_of_le e8] using ht
    exact vet (Qc hA rx.1)
  have i8 : (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) = 0 := by
    simpa using intervalIntegral.integral_congr (μ := (volume : MeasureTheory.Measure ℝ)) qr
  have b3 : (0 : ℝ) ≤ Cφ * A := Qk (Qg vij) (by linarith)
  simpa [i8] using b3
lemma vbT {A : ℝ}
    (a9 : (1 / 4 : ℝ) ≤ A) (c6 : A ≤ (2 : ℝ)) :
    (∫ (t : ℝ) in A..(2 * A), Real.sqrt (2 / |1 - t|) ∂volume) ≤ K := by
  let s (t : ℝ) : ℝ := Real.sqrt (2 / |1 - t|)
  have e8 : A ≤ 2 * A := by nlinarith [a9]
  have jg : (2 * A : ℝ) ≤ 4 := by nlinarith [c6]
  have o5 : IntervalIntegrable s volume (1 / 4 : ℝ) (4 : ℝ) := by
    simpa [s] using vbd
  have xw    :
      (∫ (t : ℝ) in A..(2 * A), s t ∂volume)
        ≤ ∫ (t : ℝ) in (1 / 4 : ℝ)..(4 : ℝ), s t ∂volume := by
    refine intervalIntegral.integral_mono_interval (μ := (volume : MeasureTheory.Measure ℝ))
      (c := (1 / 4 : ℝ)) (d := (4 : ℝ)) (a := A) (b := (2 * A))
      a9 e8 jg ?_ o5
    exact Qe (λ _t ↦ Zv _)
  simpa [K, s] using xw
lemma vcS {A : ℝ} (hA : (1 / 4 : ℝ) ≤ A) :
    K ≤ (4 * K + 1) * A := by
  have v3 : 1 ≤ 4 * A := by nlinarith [hA]
  have hK : 0 ≤ K := vhC
  nlinarith [hK, v3]
lemma veD {A : ℝ}
    (a9 : (1 / 4 : ℝ) ≤ A) (c6 : A ≤ (2 : ℝ)) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  let s (t : ℝ) : ℝ := Real.sqrt (2 / |1 - t|)
  have e8 : A ≤ 2 * A := by nlinarith [a9]
  have ag : IntervalIntegrable φ volume A (2 * A) :=
    vbI a9 c6
  have dw : IntervalIntegrable s volume A (2 * A) := by
    simpa [s] using
      vaQ a9 c6
  have x2      :
      (∫ (t : ℝ) in A..(2 * A), φ t ∂volume)
        ≤ ∫ (t : ℝ) in A..(2 * A), s t ∂volume := by
    refine intervalIntegral.integral_mono_on
      (μ := (volume : MeasureTheory.Measure ℝ)) e8 ag dw ?_
    intro t _ht
    exact vhS t
  have jz : (∫ (t : ℝ) in A..(2 * A), s t ∂volume) ≤ (4 * K + 1) * A := by
    have hK : (∫ (t : ℝ) in A..(2 * A), s t ∂volume) ≤ K := by
      simpa [s] using vbT a9 c6
    exact Qc hK (vcS a9)
  have v3 : (4 * K + 1 : ℝ) * A ≤ Cφ * A :=
    Qb vfq (by nlinarith [a9])
  exact Qc x2 (Qc jz v3)
lemma vfP {A : ℝ} (hA : 0 ≤ A) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  by_cases q5 : A = 0
  · subst q5
    simp [Cφ, φ, K]
  cases Zn A (1 / 4 : ℝ) with
  | inl j2 =>
      exact veF hA j2
  | inr m0          =>
      cases Zn (2 : ℝ) A with
      | inl mq =>
          exact veE mq
      | inr q4 =>
          exact veD m0 q4
open scoped BigOperators
lemma vff {R : ℝ} (hR : 0 < R) :
    (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R)) ≠ 0 := by
  have a4 : (0 : ℝ) < 2 * R - R := by nlinarith [hR]
  simp [Real.volume_Ioc, ENNReal.ofReal_eq_zero, not_le_of_gt a4]
lemma vdr (bad : Finset ℝ) {R : ℝ} (hR : 0 < R) :
    (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ≠ 0 := by
  have iz : (volume : MeasureTheory.Measure ℝ) (bad : Set ℝ) = 0 := by
    simpa using (bad.measure_zero (μ := (volume : MeasureTheory.Measure ℝ)))
  have d5    :
      (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R) \ (bad : Set ℝ))
        = (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R)) := by
    simpa [Set.sdiff_eq, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
      (MeasureTheory.measure_sdiff_null (s := Set.Ioc R (2 * R)) (t := (bad : Set ℝ))
        iz)
  simpa [d5] using vff hR
lemma vcp (bad : Finset ℝ) {R : ℝ} (hR : 0 < R) :
    (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ≠ 0 := by
  have ol : Set.Ioc R (2 * R) \ (bad : Set ℝ) ⊆ Set.Ioc R (2 * R) := by
    intro r hr
    exact hr.1
  have td     :
      (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ∩ Set.Ioc R (2 * R)
        = (Set.Ioc R (2 * R) \ (bad : Set ℝ)) := by
    exact Set.inter_eq_left.mpr ol
  simpa [MeasureTheory.Measure.restrict_apply, measurableSet_Ioc, td] using
    vdr bad hR
lemma vfb {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    (∫ (r : ℝ) in R..(2 * R), φ (r / a) ∂volume) ≤ Cφ * R := by
  have f4 : a ≠ 0 := QH ha
  have kb   :
      (∫ (r : ℝ) in R..(2 * R), φ (r / a) ∂volume)
        = a * (∫ (t : ℝ) in (R / a)..(2 * R / a), φ t ∂volume) := by
    simp [smul_eq_mul, mul_left_comm, mul_comm, div_eq_mul_inv, f4]
  rw [kb]
  have hA : 0 ≤ R / a := by
    exact QB hR ha.le
  have a3 : (∫ (t : ℝ) in (R / a)..(2 * (R / a)), φ t ∂volume) ≤ Cφ * (R / a) :=
    vfP (A := R / a) hA
  have b7 : (2 * R / a) = 2 * (R / a) := by ring
  have a39 :
      (∫ (t : ℝ) in (R / a)..(2 * R / a), φ t ∂volume) ≤ Cφ * (R / a) := by
    simpa [b7] using a3
  have p8 : 0 ≤ a := ha.le
  have := Qa a39 p8
  have my : a * (Cφ * (R / a)) = Cφ * R := by
    field_simp [f4]
  simpa [my, mul_assoc, mul_left_comm, mul_comm] using this
lemma vea
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (∑ i ∈ s, λ r : ℝ ↦ w i * φ (r / a i))
      volume R (2 * R) := by
  refine IntervalIntegrable.sum (μ := volume) (a := R) (b := 2 * R)
    (s := s) (f := λ i : ι ↦ λ r : ℝ ↦ w i * φ (r / a i)) ?_
  intro i hi
  have qn : IntervalIntegrable (λ r : ℝ ↦ φ (r / a i)) volume R (2 * R) :=
    vdl (a := a i) (R := R) (ha i hi) hR
  simpa [mul_assoc] using qn.const_mul (w i)
lemma vdm
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 < a i) {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in R..(2 * R), (∑ i ∈ s, λ r : ℝ ↦ w i * φ (r / a i)) r ∂volume)
      ≤ Cφ * (∑ i ∈ s, w i) * R := by
  have hint : ∀ i ∈ s, IntervalIntegrable (λ r : ℝ ↦ w i * φ (r / a i))
      volume R (2 * R) := by
    intro i hi
    have qn : IntervalIntegrable (λ r : ℝ ↦ φ (r / a i)) volume R (2 * R) :=
      vdl (a := a i) (R := R) (ha i hi) hR
    simpa [mul_assoc] using qn.const_mul (w i)
  have jy       :
      (∫ r in R..(2 * R), (∑ i ∈ s, λ r : ℝ ↦ w i * φ (r / a i)) r ∂volume)
        = ∑ i ∈ s, ∫ r in R..(2 * R), (λ r : ℝ ↦ w i * φ (r / a i)) r
            ∂volume := by
    simpa using
      (intervalIntegral.integral_finsetSum (μ := volume) (a := R) (b := 2 * R)
        (s := s) (f := λ i : ι ↦ λ r : ℝ ↦ w i * φ (r / a i)) hint)
  rw [jy]
  have c8      :
      (∑ i ∈ s, ∫ r in R..(2 * R), (λ r : ℝ ↦ w i * φ (r / a i)) r ∂volume)
        ≤ ∑ i ∈ s, w i * (Cφ * R) := by
    refine Qt ?_
    intro i hi
    have a28 :
        (∫ r in R..(2 * R), φ (r / a i) ∂volume) ≤ Cφ * R :=
      vfb (a := a i) (R := R) (ha i hi) hR
    have := Qa a28 (hw i hi)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  refine Qc c8 ?_
  have : (∑ i ∈ s, w i * (Cφ * R)) = Cφ * (∑ i ∈ s, w i) * R := by
    calc
      (∑ i ∈ s, w i * (Cφ * R)) = (∑ i ∈ s, w i) * (Cφ * R) := by
        simp [XX]
      _ = Cφ * (∑ i ∈ s, w i) * R := by
        ac_rfl
  exact Q8 this
lemma vbL
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 < a i)
    (bad : Finset ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Set.Ioc R (2 * R), r ∉ bad ∧
      (∑ i ∈ s, w i * φ (r / a i)) ≤ Cφ * (∑ i ∈ s, w i) := by
  by_contra a59
  have dd      :
      ∀ r ∈ Set.Ioc R (2 * R), r ∉ bad →
        Cφ * (∑ i ∈ s, w i) < (∑ i ∈ s, w i * φ (r / a i)) := by
    intro r hr ea
    have : ¬(∑ i ∈ s, w i * φ (r / a i)) ≤ Cφ * (∑ i ∈ s, w i) := by
      intro a3
      exact a59 ⟨r, hr, ea, a3⟩
    exact QU this
  let g : ℝ → ℝ := ∑ i ∈ s, λ r : ℝ ↦ w i * φ (r / a i)
  have tj : IntervalIntegrable g volume R (2 * R) := by
    simpa [g] using vea s w a ha hR.le
  have fj :
      IntervalIntegrable (λ _r : ℝ ↦ Cφ * (∑ i ∈ s, w i)) volume R (2 * R) :=
    intervalIntegrable_const
  have ky       :
      (volume.restrict (Set.Ioc R (2 * R)))
        {r | Cφ * (∑ i ∈ s, w i) < g r} ≠ 0 := by
    have a61 : Set.Ioc R (2 * R) \ (bad : Set ℝ) ⊆ {r | Cφ * (∑ i ∈ s, w i) < g r} := by
      intro r hr
      have eb : r ∈ Set.Ioc R (2 * R) := hr.1
      have ea : r ∉ bad := by simpa using hr.2
      simpa [g] using dd r eb ea
    have a3  :
        (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ))
          ≤ (volume.restrict (Set.Ioc R (2 * R))) {r | Cφ * (∑ i ∈ s, w i) < g r} :=
      MeasureTheory.measure_mono a61
    have xb :
        (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ≠ 0 := by
      exact vcp bad hR
    intro i8
    have : (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) = 0 :=
      le_antisymm (Qc a3 (Q8 i8)) (by positivity)
    exact xb this
  have pb      :
      (∫ r in R..(2 * R), (Cφ * (∑ i ∈ s, w i)) ∂volume)
        < ∫ r in R..(2 * R), g r ∂volume := by
    have n8 : R ≤ 2 * R := by nlinarith [hR.le]
    refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero (μ := volume)
      (a := R) (b := 2 * R) (f := λ _ ↦ (Cφ * (∑ i ∈ s, w i))) (g := g)
      n8 fj tj ?_ ky
    have bb : ∀ᵐ r ∂ (volume.restrict (Set.Ioc R (2 * R))), r ∈ Set.Ioc R (2 * R) :=
      MeasureTheory.ae_restrict_mem (by simp)
    have ox :
        ∀ᵐ r ∂ (volume.restrict (Set.Ioc R (2 * R))), r ∉ (bad : Set ℝ) := by
      simpa using
        (bad.finite_toSet.countable.ae_notMem (μ := (volume.restrict (Set.Ioc R (2 * R)))))
    filter_upwards [bb, ox] with r eb ke
    have gn : r ∉ bad := by simpa using ke
    exact Qg (by simpa [g] using dd r eb gn)
  have ct :
      (∫ r in R..(2 * R), (Cφ * (∑ i ∈ s, w i)) ∂volume) = Cφ * (∑ i ∈ s, w i) * R := by
    simp [QY, sub_eq_add_neg, mul_comm]
    ring
  have ye :
      (∫ r in R..(2 * R), g r ∂volume) ≤ Cφ * (∑ i ∈ s, w i) * R := by
    simpa [g] using vdm s w a hw ha hR.le
  have : ¬(Cφ * (∑ i ∈ s, w i) * R < Cφ * (∑ i ∈ s, w i) * R) := lt_irrefl _
  have pq : Cφ * (∑ i ∈ s, w i) * R < Cφ * (∑ i ∈ s, w i) * R := by
    have := pb
    simpa [ct] using (this.trans_le ye)
  exact this pq
end CartanBound
end Complex
end
section
noncomputable section
namespace Complex.Hadamard
open Complex Real
lemma vdO
    {m : ℕ} {τ r : ℝ} {u a : ℂ}
    (hur : ‖u‖ = r)
    (gw : (m : ℝ) ≤ τ) :
    max 1 (‖u / a‖ ^ m) ≤ 1 + (r / ‖a‖) ^ τ := by
  by_cases hx : ‖u / a‖ ≤ 1
  · have gs : ‖u / a‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg (u / a)) hx
    have a8 : 0 ≤ r := by simpa [hur] using (norm_nonneg u)
    have e7 : 0 ≤ r / ‖a‖ := QB a8 (norm_nonneg a)
    have b3 : 0 ≤ (r / ‖a‖) ^ τ := Qm e7 τ
    have sw : (1 : ℝ) ≤ 1 + (r / ‖a‖) ^ τ := Qr b3
    have ma : ‖u / a‖ ^ m ≤ 1 + (r / ‖a‖) ^ τ := gs.trans sw
    exact (max_le_iff).2 ⟨sw, ma⟩
  · have f9 : 1 < ‖u / a‖ := QU hx
    have a7 :
        (‖u / a‖ : ℝ) ^ (m : ℝ) ≤ (‖u / a‖ : ℝ) ^ τ :=
      Za (Qg f9) gw
    have wy : ‖u / a‖ ^ m ≤ (‖u / a‖ : ℝ) ^ τ := by
      simpa [Real.rpow_natCast] using a7
    have kx : max 1 (‖u / a‖ ^ m) ≤ 1 + ‖u / a‖ ^ m := by
      refine max_le (Qr (by positivity)) (QR (by positivity))
    have : max 1 (‖u / a‖ ^ m) ≤ 1 + (‖u / a‖ : ℝ) ^ τ :=
      kx.trans (by nlinarith [wy])
    simpa [norm_div, hur] using this
lemma vdt
    {m : ℕ} {τ r : ℝ} {u a : ℂ}
    (hur : ‖u‖ = r) (ha : a ≠ 0) (hr : r ≠ ‖a‖)
    (gw : (m : ℝ) ≤ τ) :
    ‖(vae m (u / a))⁻¹‖
      ≤ Real.exp (CartanBound.φ (r / ‖a‖) + (m : ℝ) * (1 + (r / ‖a‖) ^ τ)) := by
  have kz :
      Real.log ‖(1 : ℂ) - u / a‖ ≥ -CartanBound.φ (r / ‖a‖) :=
    CartanBound.vev (hur := hur) (ha := ha) (hr := hr)
  have e7 :=
    vcc (m := m) (z := (u / a))
  have ew    :
      Real.log ‖vae m (u / a)‖
        ≥ -CartanBound.φ (r / ‖a‖) - (m : ℝ) * max 1 (‖u / a‖ ^ m) := by
    have kl :=
      vcw m (u / a)
    linarith [e7, kz, kl]
  have w9 :
      max 1 (‖u / a‖ ^ m) ≤ 1 + (r / ‖a‖) ^ τ :=
    vdO (m := m) (τ := τ) (r := r) (u := u) (a := a) hur gw
  have w8      :
      -Real.log ‖vae m (u / a)‖
        ≤ CartanBound.φ (r / ‖a‖) + (m : ℝ) * (1 + (r / ‖a‖) ^ τ) := by
    have : -Real.log ‖vae m (u / a)‖
        ≤ CartanBound.φ (r / ‖a‖) + (m : ℝ) * max 1 (‖u / a‖ ^ m) := by
      linarith [ew]
    have g0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Zk m)
    exact this.trans (by nlinarith [Qa w9 g0])
  have a4 : 0 < ‖vae m (u / a)‖ := by
    have : vae m (u / a) ≠ 0 := by
      intro h0
      have : u / a = (1 : ℂ) := (vbb m (u / a)).1 h0
      have : u = a := (Zq ha).1 this
      have : r = ‖a‖ := by simpa [this] using hur.symm
      exact (hr this).elim
    exact Qi.2 this
  have b7  :
      ‖(vae m (u / a))⁻¹‖ =
        Real.exp (-Real.log ‖vae m (u / a)‖) := by
    simp [norm_inv, Real.exp_neg, Zs a4]
  have := Qq.2 w8
  simpa [b7] using this
lemma vdC
    {m : ℕ} {τ r : ℝ} {u a : ℂ}
    (hur : ‖u‖ = r) (ha : a ≠ 0)
    (hz : ‖u / a‖ ≤ (1 / 2 : ℝ)) (dp : τ ≤ (m + 1 : ℝ)) :
    ‖(vae m (u / a))⁻¹‖ ≤ Real.exp ((2 : ℝ) * (r / ‖a‖) ^ τ) := by
  by_cases hu : u = 0
  · subst hu
    have a8 : r = 0 := by simpa [hur] using (norm_zero : ‖(0 : ℂ)‖ = 0)
    subst a8
    have h0 : 0 ≤ ((0 : ℝ) / ‖a‖) ^ τ := by
      exact Qm (by positivity : (0 : ℝ) ≤ 0 / ‖a‖) τ
    have h0' : 0 ≤ (2 : ℝ) * ((0 : ℝ) / ‖a‖) ^ τ := Qk (by norm_num) h0
    have s8 : (1 : ℝ) ≤ Real.exp ((2 : ℝ) * ((0 : ℝ) / ‖a‖) ^ τ) :=
      (Real.one_le_exp_iff).2 h0'
    simpa using s8
  have ew :=
    vcT (m := m) (z := (u / a)) hz
  have w8 : -Real.log ‖vae m (u / a)‖ ≤ (2 : ℝ) * (r / ‖a‖) ^ τ := by
    have h1 : -Real.log ‖vae m (u / a)‖ ≤ (2 : ℝ) * ‖u / a‖ ^ (m + 1) := by
      linarith [ew]
    set x : ℝ := ‖u / a‖
    have f9 : x ≤ 1 := Qc (by simpa [x] using hz) (by norm_num)
    have wf : 0 < x := by
      simpa [x] using (Qi.2 (XQ hu ha))
    have qs : τ ≤ ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using dp
    have o7 : x ^ ((m + 1 : ℕ) : ℝ) ≤ x ^ τ :=
      Real.rpow_le_rpow_of_exponent_ge wf f9 qs
    have a7 : x ^ (m + 1) ≤ x ^ τ := by
      simpa [← Real.rpow_natCast] using o7
    have h2x : (2 : ℝ) * x ^ (m + 1) ≤ (2 : ℝ) * x ^ τ :=
      Qa a7 (by positivity)
    have h2 : (2 : ℝ) * ‖u / a‖ ^ (m + 1) ≤ (2 : ℝ) * (‖u / a‖ : ℝ) ^ τ := by
      simpa [x] using h2x
    have h3 : (‖u‖ / ‖a‖) ^ τ = (r / ‖a‖) ^ τ := by
      simp [hur]
    exact (h1.trans h2).trans_eq (by simp [h3])
  have a4 : 0 < ‖vae m (u / a)‖ := by
    have : vae m (u / a) ≠ 0 := by
      intro h0
      have : u / a = (1 : ℂ) := (vbb m (u / a)).1 h0
      have : u = a := (Zq ha).1 this
      have : (‖u / a‖ : ℝ) = 1 := by simpa [this] using (by simp [ha])
      linarith [hz, this]
    exact Qi.2 this
  have b7  :
      ‖(vae m (u / a))⁻¹‖ =
        Real.exp (-Real.log ‖vae m (u / a)‖) := by
    simp [norm_inv, Real.exp_neg, Zs a4]
  have := Qq.2 w8
  simpa [b7] using this
end Complex.Hadamard
end
end
section
noncomputable section
namespace Complex.Hadamard
open scoped BigOperators
open Filter Finset Real Topology
section CartanFiniteSum
variable {α : Type*}
private lemma vaL [DecidableEq α] (s : Finset α) (u : α → ℝ) :
    Summable (λ a ↦ if a ∈ s then u a else 0) :=
  summable_of_ne_finset_zero (s := s) λ a ha ↦ by simp [ha]
private lemma vdv [DecidableEq α] (s : Finset α) (u : α → ℝ) :
    (∑' a, if a ∈ s then u a else 0) = ∑ a ∈ s, u a := by
  classical
  simpa [Finset.sum_ite] using
    (hasSum_sum_of_ne_finset_zero (s := s) (f := λ a ↦ if a ∈ s then u a else 0)
      λ a ha ↦ by simp [ha]).tsum_eq
private lemma viE (u₁ u₂ u₃ u₄ : α → ℝ)
    (h₁ : Summable u₁) (h₂ : Summable u₂) (h₃ : Summable u₃) (h₄ : Summable u₄) :
    tsum (λ a ↦ ((u₁ a + u₂ a) + u₃ a) + u₄ a)
      = tsum u₁ + tsum u₂ + tsum u₃ + tsum u₄ := by
  calc
    tsum (λ a ↦ ((u₁ a + u₂ a) + u₃ a) + u₄ a)
        = tsum (λ a ↦ (u₁ a + u₂ a) + (u₃ a + u₄ a)) := by
          simp [add_comm, add_left_comm]
    _ = tsum (λ a ↦ u₁ a + u₂ a) + tsum (λ a ↦ u₃ a + u₄ a) :=
        Xi (h₁.add h₂) (h₃.add h₄)
    _ = tsum u₁ + tsum u₂ + tsum u₃ + tsum u₄ := by
        rw [Xi h₁ h₂, Xi h₃ h₄]
        ring
end CartanFiniteSum
noncomputable def vaS (m : ℕ) (τ Sτ : ℝ) : ℝ :=
  ((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 3) * (Sτ + 1)
lemma veP {m : ℕ} {τ Sτ : ℝ} (hSτ : 0 ≤ Sτ) :
    0 ≤ vaS m τ Sτ := by
  have hS : 0 ≤ Sτ + 1 := by linarith
  have hA : 0 ≤ (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 3 := by
    have vn : 0 ≤ CartanBound.Cφ := Qg CartanBound.vij
    have g0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Zk m)
    have h4τ : 0 ≤ (4 : ℝ) ^ τ := by positivity
    nlinarith [vn, g0, h4τ]
  simpa [vaS] using Qk hA hS
lemma vaD
    {f : ℂ → ℂ} {r τ : ℝ} (hr : 0 ≤ r)
    (p : vab f (Set.univ : Set ℂ)) :
    (r / ‖vaa p‖) ^ τ =
      (r ^ τ) * ((‖vaa p‖⁻¹ : ℝ) ^ τ) := by
  have hp : 0 ≤ (‖vaa p‖⁻¹ : ℝ) := by positivity
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (QM (x := r) (y := (‖vaa p‖⁻¹ : ℝ)) (z := τ) hr hp)
lemma vcX
    {f : ℂ → ℂ} {r τ : ℝ} (hr : 0 ≤ r) :
    (∑' p : vab f (Set.univ : Set ℂ),
        (r / ‖vaa p‖) ^ τ)
      = (r ^ τ) * ∑' p : vab f (Set.univ : Set ℂ),
          ‖vaa p‖⁻¹ ^ τ := by
  calc
    (∑' p : vab f (Set.univ : Set ℂ),
        (r / ‖vaa p‖) ^ τ)
        = ∑' p : vab f (Set.univ : Set ℂ),
            (r ^ τ) * (‖vaa p‖⁻¹ : ℝ) ^ τ := by
            refine Z4 ?_
            intro p
            exact vaD (f := f) (τ := τ) hr p
    _ = (r ^ τ) * ∑' p : vab f (Set.univ : Set ℂ),
          ‖vaa p‖⁻¹ ^ τ := by
        simp [QK]
lemma vck
    {f : ℂ → ℂ} {r τ : ℝ} (hr : 0 ≤ r) (hτ_nonneg : 0 ≤ τ) :
    (∑' p : vab f (Set.univ : Set ℂ),
        (2 : ℝ) * (r / ‖vaa p‖) ^ τ)
      ≤ (2 : ℝ) * ((∑' p : vab f (Set.univ : Set ℂ),
          ‖vaa p‖⁻¹ ^ τ) + 1) * (1 + r) ^ τ := by
  set Sτ : ℝ :=
    ∑' p : vab f (Set.univ : Set ℂ), ‖vaa p‖⁻¹ ^ τ
  have u3    :
      (∑' p : vab f (Set.univ : Set ℂ),
          (2 : ℝ) * (r / ‖vaa p‖) ^ τ)
        = (2 : ℝ) * (r ^ τ) * Sτ := by
    calc
      (∑' p : vab f (Set.univ : Set ℂ),
          (2 : ℝ) * (r / ‖vaa p‖) ^ τ)
          = (2 : ℝ) * ∑' p : vab f (Set.univ : Set ℂ),
              (r / ‖vaa p‖) ^ τ := by
              simp [QK]
      _ = (2 : ℝ) * ((r ^ τ) * Sτ) := by
              rw [vcX (f := f) (τ := τ) hr]
      _ = (2 : ℝ) * (r ^ τ) * Sτ := by ring
  have g8 : 0 ≤ Sτ :=
    Zb (λ _ ↦ Qm (QG.2 (norm_nonneg _)) _)
  have vs : r ^ τ ≤ (1 + r) ^ τ :=
    Q5 (by positivity) (by linarith) hτ_nonneg
  have hS : Sτ ≤ Sτ + 1 := by linarith
  have a3 : (r ^ τ) * Sτ ≤ (1 + r) ^ τ * (Sτ + 1) :=
    Qw vs hS (by linarith) (by positivity)
  rw [u3]
  have : (2 : ℝ) * (r ^ τ) * Sτ ≤ (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
    nlinarith [a3]
  simpa [Sτ, mul_assoc, mul_left_comm, mul_comm] using this
lemma vdd
    {f : ℂ → ℂ} {r τ : ℝ} (small : Finset (vab f (Set.univ : Set ℂ)))
    (hr : 0 ≤ r) (hτ_nonneg : 0 ≤ τ)
    (hsumτ :
      Summable (λ p : vab f (Set.univ : Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ τ)) :
    (∑ p ∈ small, (r / ‖vaa p‖) ^ τ)
      ≤ ((∑' p : vab f (Set.univ : Set ℂ),
          ‖vaa p‖⁻¹ ^ τ) + 1) * (1 + r) ^ τ := by
  set Sτ : ℝ :=
    ∑' p : vab f (Set.univ : Set ℂ), ‖vaa p‖⁻¹ ^ τ
  have jx       :
      (∑ p ∈ small, (‖vaa p‖⁻¹ : ℝ) ^ τ) ≤ Sτ := by
    have y4 : ∀ p : vab f (Set.univ : Set ℂ),
        0 ≤ (‖vaa p‖⁻¹ : ℝ) ^ τ := by
      intro p
      positivity
    simpa [Sτ] using
      (ZU                   (s := small)
        (f := λ p : vab f (Set.univ : Set ℂ) ↦
          (‖vaa p‖⁻¹ : ℝ) ^ τ)
        (λ p _ ↦ y4 p) hsumτ)
  have ok      :
      ∑ p ∈ small, (r / ‖vaa p‖) ^ τ =
        (r ^ τ) * ∑ p ∈ small, (‖vaa p‖⁻¹ : ℝ) ^ τ := by
    simp [vaD (f := f) (τ := τ) hr, QO]
  have vs : r ^ τ ≤ (1 + r) ^ τ :=
    Q5 (by positivity) (by linarith) hτ_nonneg
  have hS : (∑ p ∈ small, (‖vaa p‖⁻¹ : ℝ) ^ τ) ≤ Sτ + 1 := by
    linarith [jx]
  have a3  :
      (r ^ τ) * (∑ p ∈ small, (‖vaa p‖⁻¹ : ℝ) ^ τ)
        ≤ (1 + r) ^ τ * (Sτ + 1) :=
    Qw vs hS (by positivity) (by positivity)
  simpa [Sτ, ok, mul_assoc, mul_left_comm, mul_comm] using a3
lemma veG {x₁ x₂ x₃ x₄ A B C : ℝ}
    (h₁ : x₁ ≤ A) (h₂ : x₂ ≤ B) (h₃ : x₃ ≤ B) (h₄ : x₄ ≤ C) :
    x₁ + x₂ + x₃ + x₄ ≤ A + 2 * B + C := by
  nlinarith
lemma vew
    {xφ x0 xm xt Cφ m q Y T : ℝ}
    (hφ : xφ ≤ Cφ * q * Y * T)
    (h0 : x0 ≤ m * q * Y * T)
    (hm : xm ≤ m * q * Y * T)
    (ht : xt ≤ (2 : ℝ) * Y * T) :
    xφ + x0 + xm + xt ≤ (Cφ + (2 : ℝ) * m) * q * Y * T + (2 : ℝ) * Y * T := by
  have h :=
    veG hφ h0 hm ht
  have dz    :
      Cφ * (q * (Y * T)) + 2 * (m * (q * (Y * T))) + 2 * (Y * T)
        = (Cφ + (2 : ℝ) * m) * (q * (Y * T)) + (2 : ℝ) * (Y * T) := by
    ring
  simpa [mul_assoc, dz] using h
lemma vex (A Y T : ℝ) :
    A * Y * T + (2 : ℝ) * Y * T = ((A + 2) * Y) * T := by
  ring
lemma ven {A S T : ℝ} (hS : 0 ≤ S + 1) (hT : 0 ≤ T) :
    ((A + 2) * (S + 1)) * T ≤ ((A + 3) * (S + 1)) * T := by
  have h : (A + 2) * (S + 1) ≤ (A + 3) * (S + 1) := by
    nlinarith
  exact Qb h hT
lemma vgd
    {f : ℂ → ℂ} {m : ℕ} {τ r : ℝ} (hr : 0 ≤ r)
    (small : Finset (vab f (Set.univ : Set ℂ))) :
    letI : DecidableEq (vab f (Set.univ : Set ℂ)) := Classical.decEq _
    let ap : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
    let b : vab f (Set.univ : Set ℂ) → ℝ :=
      λ   p ↦
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2 : ℝ) * (r / ap p) ^ τ
    ∀ p, 0 ≤ b p := by
  classical
  dsimp
  intro p
  let ap : vab f (Set.univ : Set ℂ) → ℝ := λ q ↦ ‖vaa q‖
  have di : ap p = ‖vaa p‖ := rfl
  by_cases hp : p ∈ small
  · have hφ : 0 ≤ CartanBound.φ (r / ap p) := CartanBound.viw (t := r / ap p)
    have g0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Zk m)
    have h1 : 0 ≤ (1 + (r / ap p) ^ τ) := by positivity
    have : 0 ≤ CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ) := by
      nlinarith [hφ, g0, h1]
    simpa [di, hp, ap] using this
  · have e7 : 0 ≤ r / ap p := QB hr (by positivity)
    have a7 : 0 ≤ (r / ap p) ^ τ := Qm e7 τ
    have : 0 ≤ (2 : ℝ) * (r / ap p) ^ τ := Qk (by norm_num) a7
    simpa [di, hp, ap] using this
lemma vfM
    {f : ℂ → ℂ} {m : ℕ} {τ r : ℝ} (hr : 0 ≤ r)
    (small : Finset (vab f (Set.univ : Set ℂ)))
    (hsumτ :
      Summable (λ p : vab f (Set.univ : Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ τ)) :
    letI : DecidableEq (vab f (Set.univ : Set ℂ)) := Classical.decEq _
    let ap : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
    let b : vab f (Set.univ : Set ℂ) → ℝ :=
      λ   p ↦
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2 : ℝ) * (r / ap p) ^ τ
    Summable b := by
  classical
  dsimp
  let ap : vab f (Set.univ : Set ℂ) → ℝ := λ q ↦ ‖vaa q‖
  let b : vab f (Set.univ : Set ℂ) → ℝ :=
    λ   p ↦
      if p ∈ small then
        CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
      else
        (2 : ℝ) * (r / ap p) ^ τ
  have hb : Summable b := by
    let b₁ : vab f (Set.univ : Set ℂ) → ℝ :=
      λ   p ↦
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else 0
    let b₂ : vab f (Set.univ : Set ℂ) → ℝ :=
      λ p ↦ if p ∈ small then 0 else (2 : ℝ) * (r / ap p) ^ τ
    have jb : b = λ p ↦ b₁ p + b₂ p := by
      funext p
      by_cases hp : p ∈ small <;> simp [b, b₁, b₂, hp]
    have uj  : Summable b₁ := by
      simpa [b₁] using
        vaL small
          (λ p ↦ CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ))
    have ui  : Summable b₂ := by
      have c1     :
          Summable (λ p ↦
            (2 : ℝ) * (r ^ τ) * (‖vaa p‖⁻¹ ^ τ)) :=
        hsumτ.mul_left ((2 : ℝ) * (r ^ τ))
      refine QD
        (λ   p ↦  by
          by_cases hp : p ∈ small
          · simp [b₂, hp]
          · have : 0 ≤ (2 : ℝ) * (r / ap p) ^ τ := by positivity
            simpa [b₂, hp] using this)
        (λ p ↦ ?_) c1
      by_cases hp : p ∈ small
      · have : 0 ≤ (2 : ℝ) * (r ^ τ) * (‖vaa p‖⁻¹ ^ τ) := by positivity
        simpa [b₂, hp] using this
      · have wr : (r / ap p) ^ τ = (r ^ τ) * (‖vaa p‖⁻¹ ^ τ) := by
          simpa [ap] using vaD (f := f) (τ := τ) hr p
        simp [b₂, hp, wr, mul_assoc, mul_left_comm, mul_comm]
    simpa [jb] using uj.add ui
  refine hb.congr ?_
  intro p
  by_cases hp : p ∈ small <;> simp [b, ap, hp]
lemma vgy
    {f : ℂ → ℂ} {τ R : ℝ} (hRpos : 0 < R) (hτ_nonneg : 0 ≤ τ)
    (small : Finset (vab f (Set.univ : Set ℂ)))
    (j2 : ∀ p ∈ small, ‖vaa p‖ ≤ 4 * R)
    (hsumτ :
      Summable
        (λ   p : vab f (Set.univ : Set ℂ) ↦
          ‖vaa p‖⁻¹ ^ τ)) :
    (small.card : ℝ)
      ≤ (4 * R) ^ τ
          * ((∑' p : vab f (Set.univ : Set ℂ),
                ‖vaa p‖⁻¹ ^ τ) + 1) := by
  classical
  set Sτ : ℝ :=
    ∑' p : vab f (Set.univ : Set ℂ), ‖vaa p‖⁻¹ ^ τ
  have c8      : (∑ p ∈ small, ‖vaa p‖⁻¹ ^ τ) ≤ Sτ := by
    have y4  :
        ∀ p : vab f (Set.univ : Set ℂ),
          0 ≤ ‖vaa p‖⁻¹ ^ τ := by
      intro p
      exact Qm (QG.2 (norm_nonneg _)) _
    simpa [Sτ] using
      (ZU                   (s := small)
        (f := λ p : vab f (Set.univ : Set ℂ) ↦
          ‖vaa p‖⁻¹ ^ τ)
        (λ p _ ↦ y4 p) hsumτ)
  have ig        :
      (small.card : ℝ) ≤ ∑ p ∈ small, (4 * R) ^ τ * ‖vaa p‖⁻¹ ^ τ := by
    have mn : (small.card : ℝ) = ∑ p ∈ small, (1 : ℝ) := by simp
    rw [mn]
    refine Qt (λ p hp ↦ ?_)
    have xe : ‖vaa p‖ ≤ 4 * R := j2 p hp
    have di : 0 < ‖vaa p‖ :=
      Qi.2 (vao p)
    have e7 : (1 : ℝ) ≤ (4 * R) / ‖vaa p‖ := by
      exact (le_div_iff₀ di).2 (by simpa [mul_one] using xe)
    have : (1 : ℝ) ≤ ((4 * R) / ‖vaa p‖) ^ τ :=
      Xm e7 hτ_nonneg
    have a2   :
        ((4 * R) / ‖vaa p‖) ^ τ =
          (4 * R) ^ τ * (‖vaa p‖)⁻¹ ^ τ := by
      have h4 : 0 ≤ (4 * R : ℝ) := by nlinarith [Qg hRpos]
      have ha : 0 ≤ (‖vaa p‖ : ℝ)⁻¹ := by positivity
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (QM            (x := (4 * R : ℝ))
          (y := (‖vaa p‖ : ℝ)⁻¹) (z := τ) h4 ha)
    have : (1 : ℝ) ≤ (4 * R) ^ τ * ‖vaa p‖⁻¹ ^ τ := by
      simpa [a2] using this
    exact this
  have yd :
      (small.card : ℝ) ≤ (4 * R) ^ τ * (∑ p ∈ small, ‖vaa p‖⁻¹ ^ τ) := by
    simpa [QO] using ig
  have gj : (small.card : ℝ) ≤ (4 * R) ^ τ * Sτ := by
    exact yd.trans (Qa c8 (by positivity))
  have fn : (4 * R) ^ τ * Sτ ≤ (4 * R) ^ τ * (Sτ + 1) := by
    refine Qa ?_ (by positivity)
    linarith
  have : (small.card : ℝ) ≤ (4 * R) ^ τ * (Sτ + 1) := gj.trans fn
  simpa [Sτ, add_comm, add_left_comm, add_assoc, mul_assoc] using this
lemma vgW
    {τ R r : ℝ} (hRpos : 0 < R) (hrpos : 0 < r) (hR_le_r : R ≤ r) (hτ_nonneg : 0 ≤ τ) :
    (4 * R) ^ τ ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ := by
  have mw : R ≤ 1 + r := by linarith [hR_le_r, Qg hrpos]
  have um : 0 ≤ (4 * R : ℝ) := by nlinarith [Qg hRpos]
  have : (4 * R) ^ τ ≤ (4 * (1 + r)) ^ τ := by
    refine Q5 um ?_ hτ_nonneg
    nlinarith [mw]
  have a0 : (4 * (1 + r)) ^ τ = (4 : ℝ) ^ τ * (1 + r) ^ τ := by
    have h4 : 0 ≤ (4 : ℝ) := by norm_num
    have h1 : 0 ≤ (1 + r : ℝ) := by positivity
    simpa [mul_assoc] using
      (QM (x := (4 : ℝ)) (y := (1 + r : ℝ)) (z := τ) h4 h1)
  simpa [a0] using this
open scoped Classical in
theorem vgb
    {f : ℂ → ℂ} {m : ℕ} {τ R r : ℝ}
    (hRpos : 0 < R)
    (hrpos : 0 < r)
    (hR_le_r : R ≤ r)
    (hτ_nonneg : 0 ≤ τ)
    (smallSet : Set (vab f (Set.univ : Set ℂ)))
    (hsmall_fin : smallSet.Finite)
    (hsmallSet :
      smallSet = {p : vab f (Set.univ : Set ℂ) | ‖vaa p‖ ≤ 4 * R})
    (hsumτ :
      Summable (λ p : vab f (Set.univ : Set ℂ) ↦ ‖vaa p‖⁻¹ ^ τ))
    (hr_phi :
      let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
      let a : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
      (∑ p ∈ small, CartanBound.φ (r / a p)) ≤ CartanBound.Cφ * (small.card : ℝ)) :
    let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
    letI : DecidableEq (vab f (Set.univ : Set ℂ)) := Classical.decEq _
    let ap : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
    let b : vab f (Set.univ : Set ℂ) → ℝ :=
      λ   p ↦
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2 : ℝ) * (r / ap p) ^ τ
    let Sτ : ℝ := ∑' p : vab f (Set.univ : Set ℂ), ‖vaa p‖⁻¹ ^ τ
    let Cprod : ℝ := vaS m τ Sτ
    ∀ s : Finset (vab f (Set.univ : Set ℂ)),
      (∑ p ∈ s, b p) ≤ Cprod * (1 + r) ^ τ := by
  classical
  intro small ap b Sτ Cprod s
  have hr : 0 ≤ r := Qg hrpos
  have g8 : 0 ≤ Sτ :=
    Zb (λ _ ↦ Qm (QG.2 (norm_nonneg _)) _)
  have dx : ∀ p, p ∈ small ↔ p ∈ smallSet := by
    intro p
    simp [small, hsmall_fin.mem_toFinset]
  have km :
      (∑ p ∈ small, CartanBound.φ (r / ap p)) ≤ CartanBound.Cφ * (small.card : ℝ) := by
    simpa [small, ap] using hr_phi
  have ja : ∀ p, 0 ≤ b p := by
    simpa [ap, b] using (vgd (f := f) (m := m) (τ := τ) (r := r) hr small)
  have r8 : Summable b := by
    simpa [ap, b] using
      (vfM (f := f) (m := m) (τ := τ) (r := r) hr small hsumτ)
  have cl : ∀ p ∈ small, ‖vaa p‖ ≤ 4 * R := by
    intro p hp
    have : p ∈ smallSet := (dx p).1 hp
    simpa [hsmallSet] using this
  have j7 : (small.card : ℝ) ≤ (4 * R) ^ τ * (Sτ + 1) := by
    simpa [Sτ, mul_assoc, add_assoc, add_left_comm, add_comm] using
      (vgy (f := f) (τ := τ) (R := R) hRpos hτ_nonneg small cl hsumτ)
  have ww : (4 * R) ^ τ ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ :=
    vgW (τ := τ) (R := R) (r := r) hRpos hrpos hR_le_r hτ_nonneg
  have iy : (small.card : ℝ) ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ * (Sτ + 1) := by
    have : (4 * R) ^ τ * (Sτ + 1) ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ * (Sτ + 1) := by
      exact Qb ww (by linarith [g8])
    exact Qc j7 this
  have fk         :
      (∑' p : vab f (Set.univ : Set ℂ), b p) ≤ Cprod * (1 + r) ^ τ := by
    let bφ : vab f (Set.univ : Set ℂ) → ℝ :=
      λ p ↦ if p ∈ small then CartanBound.φ (r / ap p) else 0
    let b0 : vab f (Set.univ : Set ℂ) → ℝ :=
      λ p ↦ if p ∈ small then (m : ℝ) else 0
    let bmτ : vab f (Set.univ : Set ℂ) → ℝ :=
      λ p ↦ if p ∈ small then (m : ℝ) * (r / ap p) ^ τ else 0
    let bt : vab f (Set.univ : Set ℂ) → ℝ :=
      λ p ↦ (2 : ℝ) * (r / ap p) ^ τ
    have bo : ∀ p, b p ≤ bφ p + b0 p + bmτ p + bt p := by
      intro p
      by_cases hp : p ∈ small
      · have e7 : 0 ≤ r / ap p := QB hr (by positivity)
        have hx : 0 ≤ (r / ap p) ^ τ := Qm e7 τ
        have a4 : 0 ≤ (2 : ℝ) * (r / ap p) ^ τ := Qk (by norm_num) hx
        simp [b, bφ, b0, bmτ, bt, hp]
        nlinarith
      · simp [b, bφ, b0, bmτ, bt, hp]
    have gx        : Summable (λ p ↦ bφ p + b0 p + bmτ p + bt p) := by
      have t2 : Summable bφ := by
        simpa [bφ] using vaL small (λ p ↦ CartanBound.φ (r / ap p))
      have t4 : Summable b0 := by
        simpa [b0] using vaL small (λ _ ↦ (m : ℝ))
      have p4 : Summable bmτ := by
        simpa [bmτ] using vaL small (λ p ↦ (m : ℝ) * (r / ap p) ^ τ)
      have t3       : Summable bt := by
        have c1 : Summable (λ p ↦
            (2 : ℝ) * (r ^ τ) * (‖vaa p‖⁻¹ ^ τ)) :=
          hsumτ.mul_left ((2 : ℝ) * (r ^ τ))
        refine c1.congr ?_
        intro p
        simp [bt, ap, vaD (f := f) (τ := τ) hr p,
          mul_assoc, mul_left_comm, mul_comm]
      have h' : Summable (λ p ↦ bφ p + b0 p + (bmτ p + bt p)) :=
        (t2.add t4).add (p4.add t3)
      simpa [add_assoc] using h'
    have s1       :
        (∑' p : vab f (Set.univ : Set ℂ), b p)
          ≤ ∑' p : vab f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p) :=
      (hasSum_le bo r8.hasSum gx.hasSum)
    have jq       :
        (∑' p : vab f (Set.univ : Set ℂ), bφ p)
          = ∑ p ∈ small, CartanBound.φ (r / ap p) := by
      classical
      simpa [bφ] using vdv small (λ p ↦ CartanBound.φ (r / ap p))
    have js       :
        (∑' p : vab f (Set.univ : Set ℂ), b0 p)
          = (m : ℝ) * (small.card : ℝ) := by
      classical
      have : (∑' p : vab f (Set.univ : Set ℂ), b0 p) = ∑ p ∈ small, (m : ℝ) := by
        simpa [b0] using vdv small (λ _ ↦ (m : ℝ))
      simp [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have gd        :
        (∑' p : vab f (Set.univ : Set ℂ), bmτ p)
          = (m : ℝ) * ∑ p ∈ small, (r / ap p) ^ τ := by
      classical
      have :
          (∑' p : vab f (Set.univ : Set ℂ), bmτ p)
            = ∑ p ∈ small, (m : ℝ) * (r / ap p) ^ τ := by
        simpa [bmτ] using vdv small (λ p ↦ (m : ℝ) * (r / ap p) ^ τ)
      simp [this, QO]
    have jr       :
        (∑' p : vab f (Set.univ : Set ℂ), bt p)
          ≤ (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
      simpa [bt, ap, Sτ] using
        vck (f := f) (τ := τ) hr hτ_nonneg
    have o4 :
        (∑ p ∈ small, (r / ap p) ^ τ) ≤ (Sτ + 1) * (1 + r) ^ τ := by
      simpa [ap, Sτ] using
        vdd (f := f) (τ := τ) small hr hτ_nonneg hsumτ
    have g0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Zk m)
    have vn : 0 ≤ CartanBound.Cφ := Qg CartanBound.vij
    have hS : 0 ≤ Sτ + 1 := by linarith [g8]
    have w3             :
        (∑' p : vab f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p))
          ≤ (((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 2) * (Sτ + 1))
              * (1 + r) ^ τ := by
      have vv    :
          (∑' p : vab f (Set.univ : Set ℂ), bφ p)
            ≤ CartanBound.Cφ * (small.card : ℝ) := by
        simpa [jq] using km
      have uq     :
          (∑' p : vab f (Set.univ : Set ℂ), b0 p)
            ≤ (m : ℝ) * (small.card : ℝ) := by
        simp [js]
      have pw      :
          (∑' p : vab f (Set.univ : Set ℂ), bmτ p) ≤
            (m : ℝ) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have h0 :
            (∑' p : vab f (Set.univ : Set ℂ), bmτ p)
              ≤ (m : ℝ) * ((Sτ + 1) * (1 + r) ^ τ) := by
          have a0 := Qa o4 g0
          simpa [gd, mul_assoc, mul_left_comm, mul_comm] using a0
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ τ :=
          Xm (by norm_num) hτ_nonneg
        have sb     :
            (m : ℝ) * ((Sτ + 1) * (1 + r) ^ τ)
              ≤ (m : ℝ) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
          have b3 : 0 ≤ (m : ℝ) * ((Sτ + 1) * (1 + r) ^ τ) := by
            have : 0 ≤ (Sτ + 1) * (1 + r) ^ τ := by positivity
            exact Qk g0 this
          simpa [mul_assoc, mul_left_comm, mul_comm] using (Qb h1 b3)
        exact h0.trans sb
      have uk     :
          (∑' p : vab f (Set.univ : Set ℂ), bt p)
            ≤ (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using jr
      have d6     :
          (∑' p : vab f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p))
            = (∑' p, bφ p) + (∑' p, b0 p) + (∑' p, bmτ p) + (∑' p, bt p) := by
        classical
        have t2 : Summable bφ := by
          simpa [bφ] using vaL small (λ p ↦ CartanBound.φ (r / ap p))
        have t4 : Summable b0 := by
          simpa [b0] using vaL small (λ _ ↦ (m : ℝ))
        have p4 : Summable bmτ := by
          simpa [bmτ] using vaL small (λ p ↦ (m : ℝ) * (r / ap p) ^ τ)
        have t3       : Summable bt := by
          have c1     :
              Summable
                (λ   p : vab f (Set.univ : Set ℂ) ↦
                  (2 : ℝ) * (r ^ τ) * ((‖vaa p‖⁻¹ : ℝ) ^ τ)) :=
            hsumτ.mul_left ((2 : ℝ) * (r ^ τ))
          refine c1.congr ?_
          intro p
          simp [bt, ap, vaD (f := f) (τ := τ) hr p,
            mul_assoc, mul_left_comm, mul_comm]
        exact viE bφ b0 bmτ bt t2 t4 p4 t3
      have v5 :
          (small.card : ℝ) ≤ (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using iy
      have qp     :
          (∑' p : vab f (Set.univ : Set ℂ), bφ p) ≤
            CartanBound.Cφ * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have : CartanBound.Cφ * (small.card : ℝ) ≤
            CartanBound.Cφ * ((4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ) :=
          Qa v5 vn
        exact vv.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)
      have pz      :
          (∑' p : vab f (Set.univ : Set ℂ), b0 p) ≤
            (m : ℝ) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have : (m : ℝ) * (small.card : ℝ) ≤ (m : ℝ) * ((4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ) :=
          Qa v5 g0
        exact uq.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)
      have u0              :
          (∑' p : vab f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p))
            ≤ (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ
              + (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
        rw [d6]
        set Y : ℝ := Sτ + 1 with hY
        set T : ℝ := (1 + r) ^ τ with hT
        have qo     :
            (∑' p : vab f (Set.univ : Set ℂ), bφ p)
              ≤ CartanBound.Cφ * (4 : ℝ) ^ τ * Y * T := by
          simpa [hY, hT, mul_assoc] using qp
        have py      :
            (∑' p : vab f (Set.univ : Set ℂ), b0 p)
              ≤ (m : ℝ) * (4 : ℝ) ^ τ * Y * T := by
          simpa [hY, hT, mul_assoc] using pz
        have mo       :
            (∑' p : vab f (Set.univ : Set ℂ), bmτ p)
              ≤ (m : ℝ) * (4 : ℝ) ^ τ * Y * T := by
          simpa [hY, hT, mul_assoc] using pw
        have pv :
            (∑' p : vab f (Set.univ : Set ℂ), bt p) ≤ (2 : ℝ) * Y * T := by
          simpa [hY, hT, mul_assoc] using uk
        have d9 :=
          vew
            (q := (4 : ℝ) ^ τ) qo py mo pv
        simpa [Y, T, add_assoc] using d9
      have dz    :
          (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ
              + (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ
            = (((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 2) * (Sτ + 1)) * (1 + r) ^ τ := by
        exact vex
          ((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ) (Sτ + 1) ((1 + r) ^ τ)
      rw [← dz]
      exact u0
    have ql      :
        (((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 2) * (Sτ + 1)) * (1 + r) ^ τ
          ≤ Cprod * (1 + r) ^ τ := by
      simpa [Cprod, vaS, mul_assoc, mul_left_comm, mul_comm] using
        ven
          (A := (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ)
          (S := Sτ) (T := (1 + r) ^ τ) hS (by positivity)
    exact (Qc (Qc s1 w3) ql)
  have ck :
      (∑ p ∈ s, b p) ≤ (∑' p : vab f (Set.univ : Set ℂ), b p) := by
    simpa using
      (ZU (s := s) (f := b) (λ p _ ↦ ja p) r8)
  exact ck.trans fk
end Complex.Hadamard
end
end
section
noncomputable section
open scoped BigOperators
open Filter Finset Real Topology
lemma Finset.vhY {α : Type} (s : Finset α) (a : α → ℝ) (b : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (n8 : ∀ x ∈ s, a x ≤ Real.exp (b x)) :
    (∏ x ∈ s, a x) ≤ Real.exp (∑ x ∈ s, b x) := by
  calc
    (∏ x ∈ s, a x) ≤ ∏ x ∈ s, Real.exp (b x) := Finset.prod_le_prod ha n8
    _ = Real.exp (∑ x ∈ s, b x) := by
      simpa using (Real.exp_sum (s := s) (f := b)).symm
lemma vft {α : Type} {f : α → ℝ} {a : ℝ}
    (hf : HasProd f a (SummationFilter.unconditional α))
    {B : ℝ} (hB : ∀ s : Finset α, (∏ x ∈ s, f x) ≤ Real.exp B) :
    a ≤ Real.exp B :=
  hasProd_le_of_prod_le (L := (SummationFilter.unconditional α)) hf hB
lemma vfr {α : Type} {fac : α → ℂ} {F : ℂ}
    (f2 : HasProd fac F (SummationFilter.unconditional α)) (hF : F ≠ 0) :
    HasProd (λ x ↦ (fac x)⁻¹) (F⁻¹) (SummationFilter.unconditional α) := by
  change
    Tendsto (λ s : Finset α ↦ ∏ x ∈ s, (fac x)⁻¹)
      (SummationFilter.unconditional α).filter (𝓝 (F⁻¹))
  have d3    :
      Tendsto (λ s : Finset α ↦ ∏ x ∈ s, fac x)
        (SummationFilter.unconditional α).filter (𝓝 F) := by
    simpa [HasProd] using f2
  have c0   :
      Tendsto (λ s : Finset α ↦ (∏ x ∈ s, fac x)⁻¹)
        (SummationFilter.unconditional α).filter (𝓝 (F⁻¹)) :=
    d3.inv₀ hF
  refine c0.congr' (Qe ?_)
  intro s
  simp [XA]
lemma vez {α : Type} {fac : α → ℂ} {F : ℂ}
    (f2 : HasProd fac F (SummationFilter.unconditional α)) (hF : F ≠ 0) :
    HasProd (λ x ↦ ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α) := by
  change
    Tendsto (λ s : Finset α ↦ ∏ x ∈ s, ‖(fac x)⁻¹‖)
      (SummationFilter.unconditional α).filter (𝓝 ‖F⁻¹‖)
  have a5 := (vfr f2 hF).norm
  refine a5.congr' (Qe ?_)
  intro s
  simp [norm_inv, XA]
lemma vcI {α : Type} {fac : α → ℂ} {F : ℂ}
    (f2 : HasProd fac F (SummationFilter.unconditional α))
    (b : α → ℝ) (B : ℝ)
    (d8 : ∀ x, ‖(fac x)⁻¹‖ ≤ Real.exp (b x))
    (c3 : ∀ s : Finset α, (∑ x ∈ s, b x) ≤ B) :
    ‖F⁻¹‖ ≤ Real.exp B := by
  by_cases hF : F = 0
  · subst hF
    simpa using exp_nonneg B
  have a5 :
      HasProd (λ x ↦ ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α) :=
    vez f2 hF
  have d3 : ∀ s : Finset α, (∏ x ∈ s, ‖(fac x)⁻¹‖) ≤ Real.exp B := by
    intro s
    have h0 : ∀ x ∈ s, 0 ≤ ‖(fac x)⁻¹‖ := by intro _ _; positivity
    have h1 : (∏ x ∈ s, ‖(fac x)⁻¹‖) ≤ Real.exp (∑ x ∈ s, b x) := by
      refine Finset.vhY s (a := λ x ↦ ‖(fac x)⁻¹‖) (b := b) h0 ?_
      intro x hx
      simpa using d8 x
    have h2 : Real.exp (∑ x ∈ s, b x) ≤ Real.exp B :=
      Qq.2 (c3 s)
    exact h1.trans h2
  exact vft a5 d3
end
end
section
open Metric
namespace Complex
theorem vef {f : ℂ → ℂ} {M r R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    (hr : 0 < r) (c5 : r < R) (hM : 0 < M) (i6 : f 0 = 0)
    (fc : ∀ w, ‖w‖ ≤ R → (f w).re ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ 2 * M * r / (R - r) := by
  have hR : 0 < R := Xz hr c5
  have c7 : z ∈ Metric.ball (0 : ℂ) R := by
    rw [QT, dist_zero_right]
    exact hz.trans_lt c5
  have pn : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    intro w hw
    have rl : w ∈ Metric.closedBall (0 : ℂ) R := ball_subset_closedBall hw
    exact (hf w rl).differentiableAt.differentiableWithinAt
  have tq : Set.MapsTo f (Metric.ball (0 : ℂ) R) {w | w.re ≤ M} := by
    intro w hw
    simp only [Set.mem_ofPred_eq]
    have rl : ‖w‖ < R := by simpa [QT, dist_zero_right] using hw
    exact fc w rl.le
  have hbc :=
    borelCaratheodory_zero hM pn tq hR c7 i6
  have ak : ‖z‖ < R := by
    rw [QT, dist_zero_right] at c7
    exact c7
  have en : ‖z‖ / (R - ‖z‖) ≤ r / (R - r) := by
    have wt : 0 < R - r := XB.mpr c5
    have t0 : 0 < R - ‖z‖ := XB.mpr ak
    rw [div_le_div_iff₀ t0 wt]
    nlinarith [hz, norm_nonneg z]
  have hM' : 0 ≤ 2 * M := Qk (by norm_num) (Qg hM)
  calc ‖f z‖
      ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hbc
    _ ≤ 2 * M * (r / (R - r)) := by
        simpa [Q1] using Qa en hM'
    _ = 2 * M * r / (R - r) := by ring
end Complex
end
section
noncomputable section
namespace Complex
namespace Hadamard
open Complex Real BigOperators Finset Set Filter Topology Metric
open scoped Topology
theorem vdq {H : ℂ → ℂ} {n : ℕ}
    (hH : Differentiable ℂ H)
    (d7 : ∀ z, H z ≠ 0)
    (qa : ∃ C > 0, ∀ z, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ n)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z, H z = Complex.exp (Polynomial.eval z P) := by
  classical
  rcases qa with ⟨C, d4, hC⟩
  let L : ℂ → ℂ := λ z ↦ deriv H z / H z
  have pp : Differentiable ℂ (deriv H) := by
    intro z
    exact ((hH.analyticAt z).deriv).differentiableAt
  have hL : Differentiable ℂ L := by
    simpa [L] using! (pp.div hH d7)
  let h : ℂ → ℂ := λ z ↦ Complex.wedgeIntegral (0 : ℂ) z L
  have s4 : ∀ z, HasDerivAt h (L z) z := by
    intro z
    let r : ℝ := ‖z‖ + 1
    have hrpos : 0 < r := by
      dsimp [r]; linarith [norm_nonneg z]
    have c7 : z ∈ Metric.ball (0 : ℂ) r := by
      have : dist z (0 : ℂ) < r := by simp [r, dist_zero_right]
      simpa [QT] using this
    have mm : Complex.IsConservativeOn L (Metric.ball (0 : ℂ) r) :=
      (hL.differentiableOn).isConservativeOn
    have b4 : ContinuousOn L (Metric.ball (0 : ℂ) r) :=
      hL.continuous.continuousOn
    simpa [h, r] using mm.hasDerivAt_wedgeIntegral (f_cont := b4) (hz := c7)
  have hh : Differentiable ℂ h := λ z ↦ (s4 z).differentiableAt
  have a54 : ∀ z, deriv h z = L z := λ z ↦ (s4 z).deriv
  let k : ℂ → ℂ := λ z ↦ h z + Complex.log (H 0)
  have hk : Differentiable ℂ k := hh.add_const (Complex.log (H 0))
  have ia     : ∀ z, H z = Complex.exp (k z) := by
    let F : ℂ → ℂ := λ z ↦ Complex.exp (k z) / H z
    have nb       : ∀ z, deriv F z = 0 := by
      intro z
      have ve : HasDerivAt H (deriv H z) z := (hH z).hasDerivAt
      have ta : HasDerivAt k (L z) z := by
        have tg : HasDerivAt h (L z) z := s4 z
        simpa [k, L] using tg.add_const (Complex.log (H 0))
      have nd : HasDerivAt (λ w ↦ Complex.exp (k w)) (Complex.exp (k z) * L z) z :=
        (HasDerivAt.cexp ta)
      have a71 := (HasDerivAt.div nd ve (d7 z))
      have :
          deriv F z =
            ((Complex.exp (k z) * L z) * H z - Complex.exp (k z) * deriv H z) / (H z) ^ 2 := by
        simpa [F] using! a71.deriv
      rw [this]
      have ei :
          (Complex.exp (k z) * L z) * H z - Complex.exp (k z) * deriv H z = 0 := by
        dsimp [L]
        field_simp [d7 z]
        ring
      simp [ei]
    have qj : Differentiable ℂ F := (hk.cexp).div hH d7
    have nc : ∀ z, F z = F 0 := by
      intro z
      exact is_const_of_deriv_eq_zero qj nb z 0
    have hF0 : F 0 = 1 := by
      have hh0 : h 0 = 0 := by simp [h, Complex.wedgeIntegral]
      have db : k 0 = Complex.log (H 0) := by simp [k, hh0]
      have hH0 : H 0 ≠ 0 := d7 0
      simp [F, db, Complex.exp_log hH0, hH0]
    intro z
    have : F z = 1 := by simpa [hF0] using (nc z)
    have je : H z ≠ 0 := d7 z
    have : Complex.exp (k z) / H z = 1 := by simpa [F] using this
    have : Complex.exp (k z) = H z := by
      field_simp [je] at this
      simpa using this
    exact this.symm
  have co          : ∀ z, (k z).re ≤ C * (1 + ‖z‖) ^ n := by
    intro z
    have je : H z ≠ 0 := d7 z
    have a4 : 0 < ‖H z‖ := Qi.mpr je
    have m6 : Real.log ‖H z‖ ≤ C * (1 + ‖z‖) ^ n := by
      have := Ql a4 (hC z)
      simpa [XI] using this
    have x1 : Real.log ‖H z‖ = (k z).re := by
      have : ‖H z‖ = Real.exp (k z).re := by
        simpa [ia z] using (Complex.norm_exp (k z))
      calc
        Real.log ‖H z‖ = Real.log (Real.exp (k z).re) := by simp [this]
        _ = (k z).re := by simp
    simpa [x1] using m6
  have j5                       : ∀ m : ℕ, n < m → iteratedDeriv m k 0 = 0 := by
    intro m hm
    have bf : 0 < (m - n : ℕ) := Wh hm
    have b77 : m - n ≠ 0 := (XW.1 bf)
    let f : ℂ → ℂ := λ z ↦ k z - k 0
    have hf : Differentiable ℂ f := hk.sub_const (k 0)
    have i6 : f 0 = 0 := by simp [f]
    have cp          : ∀ R : ℝ, 0 < R →
        ∀ z, ‖z‖ ≤ R → (f z).re ≤ C * (1 + R) ^ n + ‖k 0‖ := by
      intro R hRpos z ak
      have sy : (k z).re ≤ C * (1 + ‖z‖) ^ n := co z
      have a40 : (k z).re ≤ C * (1 + R) ^ n := by
        have h1 : (1 + ‖z‖ : ℝ) ≤ 1 + R := by linarith
        have a7 : (1 + ‖z‖ : ℝ) ^ n ≤ (1 + R) ^ n :=
          pow_le_pow_left₀ (by linarith [norm_nonneg z]) h1 n
        exact sy.trans (Qa a7 (Qg d4))
      have a64 : -(k 0).re ≤ ‖k 0‖ := by
        have h9 : |(k 0).re| ≤ ‖k 0‖ := Zz (k 0)
        have a31 : -(k 0).re ≤ |(k 0).re| := by simpa using (neg_le_abs (k 0).re)
        exact a31.trans h9
      have : (f z).re ≤ C * (1 + R) ^ n + ‖k 0‖ := by
        have : (f z).re = (k z).re - (k 0).re := by simp [f, sub_eq_add_neg]
        nlinarith [this, a40, a64]
      exact this
    have s7               : ∀ R : ℝ, 0 < R →
        ∀ z, ‖z‖ ≤ R / 2 → ‖f z‖ ≤ 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
      intro R hRpos z hz
      have cb : 0 < R / 2 := by nlinarith
      have c5 : R / 2 < R := by nlinarith
      have zh : 0 < (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        have : 0 ≤ C * (1 + R) ^ n := by
          refine Qk (Qg d4) ?_
          exact QQ (by linarith) _
        nlinarith [this, norm_nonneg (k 0)]
      have po : AnalyticOnNhd ℂ f (Metric.closedBall 0 R) := by
        intro w _hw
        exact (hf.analyticAt w)
      have fc : ∀ w, ‖w‖ ≤ R → (f w).re ≤ (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        intro w hw
        have := cp R hRpos w hw
        linarith
      have yk :=
        vef (f := f) (r := R / 2) (R := R)
          (M := (C * (1 + R) ^ n + ‖k 0‖ + 1))
          po cb c5 zh i6 fc (z := z) hz
      have c1     :
          2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) * (R / 2) / (R - R / 2)
            = 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        field_simp [hRpos.ne'] ; ring
      simpa [c1] using yk
    have qm      : ∀ R : ℝ, 0 < R →
        ‖iteratedDeriv m f 0‖ ≤
          (m.factorial : ℝ) * (2 * (C * (1 + R) ^ n + ‖k 0‖ + 1)) / (R / 2) ^ m := by
      intro R hRpos
      have cb : 0 < R / 2 := by nlinarith
      have cq : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) (R / 2)) := hf.diffContOnCl
      have z5            :
          ∀ z ∈ Metric.sphere (0 : ℂ) (R / 2),
            ‖f z‖ ≤ 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        intro z hz
        have m2 : ‖z‖ ≤ R / 2 := by
          simpa [X4, dist_zero_right] using (Q8 hz)
        exact s7 R hRpos z m2
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := m) (c := (0 : ℂ))
          (R := R / 2) (C := 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1))
          (hR := cb) cq z5)
    have fe         : iteratedDeriv m f 0 = 0 := by
      by_contra f1
      have ha : 0 < ‖iteratedDeriv m f 0‖ := Qi.2 f1
      let RHS : ℝ → ℝ := λ R ↦
        (m.factorial : ℝ) * (2 * (C * (1 + R) ^ n + ‖k 0‖ + 1)) / (R / 2) ^ m
      have pd : ∀ R : ℝ, 0 < R → ‖iteratedDeriv m f 0‖ ≤ RHS R := by
        intro R hRpos
        simpa [RHS] using qm R hRpos
      have ca           : Tendsto RHS atTop (𝓝 0) := by
        let K : ℝ := ‖k 0‖ + 1
        have el : 0 < m := Q2 (Zk n) hm
        have g0 : m ≠ 0 := QH el
        have sc     : Tendsto (λ R : ℝ ↦ R ^ n / (R / 2) ^ m) atTop (𝓝 0) := by
          have bi :
              (λ R : ℝ ↦ R ^ n / (R / 2) ^ m) = λ R : ℝ ↦ (2 : ℝ) ^ m * (R ^ n / R ^ m) := by
            funext R
            simp [div_eq_mul_inv, mul_pow, mul_assoc, mul_comm]
          have d9    : Tendsto (λ R : ℝ ↦ R ^ n / R ^ m) atTop (𝓝 0) := by
            have hp : m - n ≠ 0 := (XW.1 (Wh hm))
            have bd : Tendsto (λ R : ℝ ↦ (R ^ (m - n))⁻¹) atTop (𝓝 0) := by
              simpa using (tendsto_pow_neg_atTop (𝕜 := ℝ) (n := m - n) hp)
            have b7  : (λ R : ℝ ↦ (R ^ (m - n))⁻¹) =ᶠ[atTop] λ R : ℝ ↦ R ^ n / R ^ m := by
              have a69  : (λ R : ℝ ↦ R ^ n / R ^ m) =ᶠ[atTop] λ R : ℝ ↦ (R ^ (m - n))⁻¹ := by
                filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
                have a3 : n ≤ m := Qg hm
                have xo : n + (m - n) = m := Nat.add_sub_of_le a3
                have b5 : R ^ n ≠ 0 := Zh n hR
                calc
                  R ^ n / R ^ m = R ^ n / R ^ (n + (m - n)) := by simp [xo]
                  _ = R ^ n * ((R ^ (m - n))⁻¹ * (R ^ n)⁻¹) := by
                        simp [pow_add, div_eq_mul_inv, mul_comm]
                  _ = (R ^ (m - n))⁻¹ := by
                        ring_nf
                        simp [b5]
              exact a69.symm
            exact ZQ b7 bd
          have : Tendsto (λ R : ℝ ↦ (2 : ℝ) ^ m * (R ^ n / R ^ m)) atTop (𝓝 ((2 : ℝ) ^ m * 0)) :=
            QP.mul d9
          simpa [bi] using this
        have c0 : Tendsto (λ R : ℝ ↦ ((R / 2) ^ m)⁻¹) atTop (𝓝 0) := by
          have a2 : Tendsto (λ R : ℝ ↦ R / 2) atTop atTop :=
            (tendsto_id.atTop_div_const (r := (2 : ℝ)) (by norm_num : (0 : ℝ) < 2))
          have a7 : Tendsto (λ R : ℝ ↦ (R / 2) ^ m) atTop atTop :=
            (Filter.tendsto_pow_atTop (α := ℝ) (n := m) g0).comp a2
          simpa using! a7.inv_tendsto_atTop
        have a2 : Tendsto (λ R : ℝ ↦ (1 + R) / R) atTop (𝓝 (1 : ℝ)) := by
          have ya : Tendsto (λ R : ℝ ↦ (R : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
          have mr : Tendsto (λ R : ℝ ↦ (1 : ℝ) + (R : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
            simpa using (QP.add ya)
          have b7 : (λ R : ℝ ↦ (1 + R) / R) =ᶠ[atTop] λ R : ℝ ↦ (1 : ℝ) + (R : ℝ)⁻¹ := by
            filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
            field_simp [hR]; ring
          exact ZQ b7.symm mr
        have mi : Tendsto (λ R : ℝ ↦ ((1 + R) / R) ^ n) atTop (𝓝 (1 : ℝ)) := by
          simpa using (a2.pow n)
        have w6             :
            Tendsto (λ R : ℝ ↦ (1 + R) ^ n / (R / 2) ^ m) atTop (𝓝 (0 : ℝ)) := by
          have b7  :
              (λ   R : ℝ ↦  (1 + R) ^ n / (R / 2) ^ m)
                =ᶠ[atTop] λ R : ℝ ↦ ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m) := by
            filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
            have zd : (R ^ n : ℝ) ≠ 0 := Zh n hR
            have bi     :
                ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m) = (1 + R) ^ n / (R / 2) ^ m := by
              calc
                ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m)
                    = ((1 + R) ^ n / R ^ n) * (R ^ n / (R / 2) ^ m) := by
                        simp [div_pow]
                _ = ((1 + R) ^ n * R ^ n) / (R ^ n * (R / 2) ^ m) := by
                        simp [div_mul_div_comm, mul_comm]
                _ = ((1 + R) ^ n * R ^ n) / ((R / 2) ^ m * R ^ n) := by
                        simp [mul_comm]
                _ = (1 + R) ^ n / (R / 2) ^ m := by
                        simpa [mul_assoc, mul_comm, mul_left_comm] using
                          (mul_div_mul_right (a := (1 + R) ^ n) (b := (R / 2) ^ m) zd)
            exact bi.symm
          have a0   :
              Tendsto
                (λ R : ℝ ↦ ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m))
                atTop (𝓝 (0 : ℝ)) := by
            simpa [mul_zero] using (mi.mul sc)
          exact ZQ b7.symm a0
        have h1 : Tendsto (λ R : ℝ ↦ C * ((1 + R) ^ n / (R / 2) ^ m)) atTop (𝓝 0) := by
          simpa using (QP.mul w6)
        have h2 : Tendsto (λ R : ℝ ↦ K * ((R / 2) ^ m)⁻¹) atTop (𝓝 0) := by
          simpa using (QP.mul c0)
        have c3   :
            Tendsto
              (λ R : ℝ ↦ C * ((1 + R) ^ n / (R / 2) ^ m) + K * ((R / 2) ^ m)⁻¹)
              atTop (𝓝 0) := by
          simpa using (h1.add h2)
        have kb   :
            (λ   R : ℝ ↦  (C * (1 + R) ^ n + K) / (R / 2) ^ m)
              = λ R : ℝ ↦ C * ((1 + R) ^ n / (R / 2) ^ m) + K * ((R / 2) ^ m)⁻¹ := by
          funext R
          simp [div_eq_mul_inv, mul_add, mul_assoc, mul_comm]
        have e7 : Tendsto (λ R : ℝ ↦ (C * (1 + R) ^ n + K) / (R / 2) ^ m) atTop (𝓝 0) := by
          simpa [kb] using c3
        have c1     :
            Tendsto (λ _ : ℝ ↦ (m.factorial : ℝ) * (2 : ℝ)) atTop
              (𝓝 ((m.factorial : ℝ) * (2 : ℝ))) := QP
        have a0   : Tendsto (λ R : ℝ ↦ ((m.factorial : ℝ) * (2 : ℝ)) *
              ((C * (1 + R) ^ n + K) / (R / 2) ^ m)) atTop (𝓝 0) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using (c1.mul e7)
        have qg      : RHS = λ R : ℝ ↦ ((m.factorial : ℝ) * (2 : ℝ)) *
              ((C * (1 + R) ^ n + K) / (R / 2) ^ m) := by
          funext R
          dsimp [RHS, K]
          ring_nf
        simpa [qg] using a0
      have j2 : ∀ᶠ R in atTop, RHS R < ‖iteratedDeriv m f 0‖ / 2 :=
        (tendsto_order.1 ca).2 _ (half_pos ha)
      have x3 : ∀ᶠ R in atTop, ‖iteratedDeriv m f 0‖ ≤ RHS R := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hRpos
        exact pd R hRpos
      rcases (x3.and j2).exists with ⟨R, a3, c5⟩
      have : ‖iteratedDeriv m f 0‖ < ‖iteratedDeriv m f 0‖ :=
        (Q2 a3 c5).trans (half_lt_self ha)
      exact lt_irrefl _ this
    have el : 0 < m := Q2 (Zk n) hm
    have g0 : m ≠ 0 := QH el
    have a41 : ContDiffAt ℂ (↑m) k (0 : ℂ) := (hk.analyticAt 0).contDiffAt
    have a55 : ContDiffAt ℂ (↑m) (λ _ : ℂ ↦ k 0) (0 : ℂ) := contDiffAt_const
    have d2   :
        iteratedDeriv m f 0 =
          iteratedDeriv m k 0 - iteratedDeriv m (λ _ : ℂ ↦ k 0) 0 := by
      simpa [f] using! (iteratedDeriv_sub (n := m) (x := (0 : ℂ)) a41 a55)
    have pr : iteratedDeriv m (λ _ : ℂ ↦ k 0) 0 = 0 := by
      simp [iteratedDeriv_const, g0]
    have yj : iteratedDeriv m f 0 = iteratedDeriv m k 0 := by
      simp [d2, pr]
    simpa [yj] using fe
  let P : Polynomial ℂ :=
    ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)
  have zg    : P.natDegree ≤ n := by
    have a32  :
        P.natDegree ≤
          Finset.fold max 0
            (λ   m : ℕ ↦
              (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
            (Finset.range (n + 1)) := by
      simpa [P, Function.comp] using
        (Polynomial.natDegree_sum_le (s := Finset.range (n + 1))
          (f := λ m : ℕ ↦
            Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)))
    have yf    :
        Finset.fold max 0
            (λ   m : ℕ ↦
              (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
            (Finset.range (n + 1)) ≤ n := by
      refine (Finset.fold_max_le (f := λ m : ℕ ↦
        (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
        (b := 0) (s := Finset.range (n + 1)) (c := n)).2 ?_
      refine ⟨Zk n, ?_⟩
      intro m hm
      have ba :
          (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree ≤ m :=
        Polynomial.natDegree_monomial_le _
      have xn : m ≤ n := Nat.le_of_lt_succ (Zm.1 hm)
      exact ba.trans xn
    exact a32.trans yf
  have pe      : ∀ z, k z = Polynomial.eval z P := by
    intro z
    have oj := Complex.taylorSeries_eq_of_entire' (c := (0 : ℂ)) (z := z) hk
    have dv : ∀ m : ℕ, m ∉ Finset.range (n + 1) →
        ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m) = 0 := by
      intro m bf
      have a34 : n < m := by
        have : n + 1 ≤ m := Nat.le_of_not_lt (by simpa [Zm] using bf)
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) this
      have hz : iteratedDeriv m k 0 = 0 := j5 m a34
      simp [hz]
    have u3    :
        (∑' m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m)
          = ∑ m ∈ Finset.range (n + 1), (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * z ^ m := by
      simpa [sub_zero] using (tsum_eq_sum (s := Finset.range (n + 1)) dv)
    have pm      :
        k z = ∑ m ∈ Finset.range (n + 1), (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * z ^ m := by
      calc
        k z = ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m := by
          simpa using oj.symm
        _ = _ := u3
    have zl    :
        Polynomial.eval z P =
          ∑ m ∈ Finset.range (n + 1), z ^ m * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0) := by
      classical
      change Polynomial.eval₂ (RingHom.id ℂ) z P = _
      let φ : Polynomial ℂ →+* ℂ := Polynomial.eval₂RingHom (RingHom.id ℂ) z
      change φ P = _
      simp [P, φ, Polynomial.eval₂_monomial, mul_comm]
    have mg :
        k z = ∑ m ∈ Finset.range (n + 1), z ^ m * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using pm
    simpa [zl] using mg
  refine ⟨P, zg, ?_⟩
  intro z
  have : H z = Complex.exp (k z) := by simp [ia z]
  simp [this, pe z]
end Hadamard
end Complex
end
end
section
noncomputable section
namespace Complex
namespace Hadamard
open Complex Real BigOperators Finset Set Filter Topology Metric
open scoped Topology
open Polynomial
private lemma vgj {n : ℕ} (hn : 0 < n) (w : ℂ) : ∃ z : ℂ, z ^ n = w := by
  classical
  by_cases hw : w = 0
  · subst hw
    refine ⟨0, ?_⟩
    have b5 : n ≠ 0 := XK hn
    simp [b5]
  · refine ⟨Complex.exp (Complex.log w / n), ?_⟩
    have b5 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (XK hn)
    calc
      (Complex.exp (Complex.log w / n)) ^ n
          = Complex.exp ((n : ℂ) * (Complex.log w / n)) := by
              simpa using (Complex.exp_nat_mul (Complex.log w / n) n).symm
      _ = Complex.exp (Complex.log w) := by
            have : (n : ℂ) * (Complex.log w / n) = Complex.log w := by
              field_simp [b5]
            simp [this]
      _ = w := by simpa using (Complex.exp_log hw)
private lemma vhr (a : ℂ) (ha : a ≠ 0) :
    a * ((starRingEnd ℂ) a / (‖a‖ : ℂ)) = (‖a‖ : ℂ) := by
  have o8 : 0 < ‖a‖ := Qi.mpr ha
  have kt : (‖a‖ : ℂ) ≠ 0 := by
    exact_mod_cast (QH o8)
  have a0 : a * (starRingEnd ℂ) a = (Complex.normSq a : ℂ) :=
    Complex.mul_conj a
  have b9 : (Complex.normSq a : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (Complex.normSq_eq_norm_sq a)
  have a2   : ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) = (‖a‖ : ℂ) := by
    have : ((‖a‖ ^ 2 : ℝ) : ℂ) = (‖a‖ : ℂ) * (‖a‖ : ℂ) := by
      simp [Xg]
    calc
      ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ)
          = ((‖a‖ : ℂ) * (‖a‖ : ℂ)) / (‖a‖ : ℂ) := by simp [this]
      _ = (‖a‖ : ℂ) := by
            field_simp [kt]
  calc
    a * ((starRingEnd ℂ) a / (‖a‖ : ℂ))
        = (a * (starRingEnd ℂ) a) / (‖a‖ : ℂ) := by
            simp [div_eq_mul_inv, mul_assoc]
    _ = (Complex.normSq a : ℂ) / (‖a‖ : ℂ) := by simp [a0]
    _ = ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) := by simp [b9]
    _ = (‖a‖ : ℂ) := a2
private lemma vfe
    (P : Polynomial ℂ) (hn : 0 < P.natDegree) :
    ∃ R0 : ℝ, 0 < R0 ∧
      ∀ R : ℝ, R0 ≤ R →
        ∃ z : ℂ, ‖z‖ = R ∧
          (‖P.leadingCoeff‖ / 2) * R ^ P.natDegree ≤ (P.eval z).re := by
  classical
  set n : ℕ := P.natDegree
  have b5 : 0 < n := hn
  have dl : P ≠ 0 := by
    intro h0
    simp [n, h0] at b5
  have hLC : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr dl
  set a : ℂ := P.leadingCoeff
  have ha : a ≠ 0 := hLC
  have r5 : 0 < ‖a‖ := Qi.mpr ha
  set wtarget : ℂ := (starRingEnd ℂ) a / (‖a‖ : ℂ)
  have z2            : ‖wtarget‖ = (1 : ℝ) := by
    calc
      ‖wtarget‖ = ‖(starRingEnd ℂ) a‖ / ‖(‖a‖ : ℂ)‖ := by
        simp [wtarget]
      _ = ‖a‖ / ‖a‖ := by simp
      _ = (1 : ℝ) := by
        field_simp [r5.ne']
  rcases vgj (n := n) b5 (w := wtarget) with ⟨w, hw⟩
  have og : ‖w‖ = (1 : ℝ) := by
    have a7 : (‖w‖ : ℝ) ^ n = 1 := by
      have := congrArg (λ z : ℂ ↦ ‖z‖) hw
      simpa [norm_pow, z2] using this
    have a33 : n ≠ 0 := XK b5
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) a33).1 a7
  set S : ℝ := ∑ i ∈ Finset.range n, ‖P.coeff i‖
  set R0 : ℝ := max 1 (2 * S / ‖a‖)
  refine ⟨R0, ?_, ?_⟩
  · have : (0 : ℝ) < (1 : ℝ) := by norm_num
    exact Qf this (Qh _ _)
  · intro R hR
    have q1 : (1 : ℝ) ≤ R := by
      exact Qc (Qh _ _) hR
    have y8 : 0 ≤ R := Qc (by norm_num) q1
    set z : ℂ := (R : ℂ) * w
    have g9 : ‖z‖ = R := by
      have : ‖z‖ = |R| * ‖w‖ := by
        simp [z]
      simp [this, og, Q4 y8]
    have uu     : P.eval z =
        (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + P.coeff n * z ^ n := by
      have c3 : P.eval z = ∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i := by
        have : P.natDegree + 1 = n + 1 := by simp [n]
        simpa [this] using (Polynomial.eval_eq_sum_range (p := P) z)
      have d6     :
          (∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i)
            = (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + P.coeff n * z ^ n := by
        simpa using (Q9 (f := λ i ↦ P.coeff i * z ^ i) n)
      exact c3.trans d6
    have bs           :
        ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ S * R ^ (n - 1) := by
      have h1 :
          ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ := by
        simpa using (XO (Finset.range n) (λ i ↦ P.coeff i * z ^ i))
      have d8    : ∀ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ ≤ ‖P.coeff i‖ * R ^ (n - 1) := by
        intro i hi
        have yb : i < n := Zm.mp hi
        have yc : i ≤ n - 1 := Nat.le_pred_of_lt yb
        have i7 : ‖z‖ ^ i ≤ R ^ (n - 1) := by
          have en : ‖z‖ ^ i ≤ ‖z‖ ^ (n - 1) :=
            pow_le_pow_right₀ (by simpa [g9] using q1) yc
          simpa [g9] using en
        calc
          ‖P.coeff i * z ^ i‖ = ‖P.coeff i‖ * ‖z‖ ^ i := by
            simp [norm_pow]
          _ ≤ ‖P.coeff i‖ * R ^ (n - 1) := by
            exact Qa i7 (norm_nonneg _)
      have h2 :
          ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1) := by
        exact Qt (λ i hi ↦ d8 i hi)
      have h3 :
          (∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1))
            = (∑ i ∈ Finset.range n, ‖P.coeff i‖) * R ^ (n - 1) := by
        simp [XX]
      have c8 : (∑ i ∈ Finset.range n, ‖P.coeff i‖) ≤ S := by
        simp [S]
      calc
        ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ := h1
        _ ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1) := h2
        _ = (∑ i ∈ Finset.range n, ‖P.coeff i‖) * R ^ (n - 1) := h3
        _ ≤ S * R ^ (n - 1) := by
              exact Qb c8 (QQ y8 _)
    have jd        : (P.coeff n * z ^ n).re = ‖a‖ * R ^ n := by
      have ri : w ^ n = wtarget := hw
      have ut : a * w ^ n = (‖a‖ : ℂ) := by
        have : a * w ^ n = a * wtarget := by simp [ri]
        simpa [wtarget, a] using (this.trans (vhr a ha))
      have m1 : z ^ n = ((R : ℂ) ^ n) * (w ^ n) := by
        simp [z, mul_pow, mul_comm]
      have ps : P.coeff n = a := by simp [a, n, Polynomial.coeff_natDegree]
      have a22  : ∀ m : ℕ, (((R : ℂ) ^ m).re) = R ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            simp [pow_succ, ih, mul_re]
      calc
        (P.coeff n * z ^ n).re
            = (a * z ^ n).re := by simp [ps]
        _ = (a * (((R : ℂ) ^ n) * (w ^ n))).re := by simp [m1]
        _ = (((R : ℂ) ^ n) * (a * (w ^ n))).re := by
              ring_nf
        _ = (((R : ℂ) ^ n) * (‖a‖ : ℂ)).re := by simp [ut]
        _ = (((R : ℂ) ^ n).re) * ‖a‖ := by
              simp [mul_re]
        _ = (R ^ n) * ‖a‖ := by simp [a22 n]
        _ = ‖a‖ * R ^ n := by ring
    refine ⟨z, g9, ?_⟩
    have gl        : (∑ i ∈ Finset.range n, P.coeff i * z ^ i).re
        ≥ -‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ := by
      have h9 : |(∑ i ∈ Finset.range n, P.coeff i * z ^ i).re|
          ≤ ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ :=
        Complex.abs_re_le_norm _
      have := Wj h9
      simpa using this
    have kc       :
        (P.eval z).re ≥ (P.coeff n * z ^ n).re - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ := by
      have : (P.eval z).re =
          (∑ i ∈ Finset.range n, P.coeff i * z ^ i).re + (P.coeff n * z ^ n).re := by
        simp [uu, add_comm]
      linarith [this, gl]
    have t7 : R0 ≤ R := hR
    have ze : 2 * S / ‖a‖ ≤ R := Qc (Qo _ _) t7
    have hRpos : 0 < R := Qf (by norm_num : (0 : ℝ) < 1) q1
    have fq : 0 ≤ R := Qg hRpos
    have sn : 1 ≤ n := Nat.succ_le_of_lt b5
    have gy        : S * R ^ (n - 1) ≤ (‖a‖ / 2) * R ^ n := by
      have p6 : 0 < ‖a‖ := r5
      have fn : S ≤ (‖a‖ / 2) * R := by
        have : 2 * S ≤ ‖a‖ * R := by
          have := (Qa ze (by linarith [p6.le] : (0 : ℝ) ≤ ‖a‖))
          have f1 : (‖a‖ : ℝ) ≠ 0 := QH p6
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, f1] using this
        have : S ≤ (‖a‖ * R) / 2 := by linarith
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have : S * R ^ (n - 1) ≤ (‖a‖ / 2) * R * R ^ (n - 1) := by
        have cm : 0 ≤ R ^ (n - 1) := QQ fq _
        exact Qb fn cm
      have hRR : R * R ^ (n - 1) = R ^ n := by
        have : n = (n - 1) + 1 := by
          exact (Nat.sub_add_cancel sn).symm
        rw [this, pow_succ]
        ring_nf; grind
      simpa [mul_assoc, hRR] using this
    have ij        :
        (‖a‖ / 2) * R ^ n ≤ (P.eval z).re := by
      have pc : ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ (‖a‖ / 2) * R ^ n := by
        exact bs.trans gy
      have xv : (P.coeff n * z ^ n).re = ‖a‖ * R ^ n := by simpa [a] using jd
      have gk :
          (‖a‖ * R ^ n) - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ (P.eval z).re := by
        simpa [xv] using kc
      have d2   :
          (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n ≤
            (‖a‖ * R ^ n) - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ :=
        sub_le_sub_left pc (‖a‖ * R ^ n)
      have a17 : (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n = (‖a‖ / 2) * R ^ n := by ring
      have : (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n ≤ (P.eval z).re :=
        d2.trans gk
      simpa [a17] using this
    simpa [a, n] using ij
theorem vdD
    {ρ : ℝ} (hρ : 0 ≤ ρ) (P : Polynomial ℂ)
    (b6      :
      ∃ C > 0, ∀ z : ℂ,
        Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    P.natDegree ≤ Nat.floor ρ := by
  classical
  by_cases t1 : P.natDegree = 0
  · simp [t1]
  · have xg    : 0 < P.natDegree := Zo t1
    rcases vfe (P := P) xg with ⟨R0, b36, a23⟩
    rcases b6 with ⟨C, d4, hC⟩
    have vb : 0 < ‖P.leadingCoeff‖ := by
      have dl : P ≠ 0 := by
        intro h0
        simp [h0] at t1
      have : P.leadingCoeff ≠ 0 := (Polynomial.leadingCoeff_ne_zero).2 dl
      exact Qi.2 this
    let c : ℝ := ‖P.leadingCoeff‖ / 2
    have yv : 0 < c := by
      have : (0 : ℝ) < (2 : ℝ) := by norm_num
      exact (div_pos vb this)
    have ej         : (P.natDegree : ℝ) ≤ ρ := by
      by_contra a29
      have xi : ρ < (P.natDegree : ℝ) := QU a29
      let δ : ℝ := (P.natDegree : ℝ) - ρ
      have hδ : 0 < δ := XB.2 xi
      let K0 : ℝ := (C * (2 : ℝ) ^ ρ) / c
      have hK0 : ∃ R1, ∀ R ≥ R1, K0 + 1 ≤ R ^ δ := by
        have h : ∀ᶠ R in (atTop : Filter ℝ), K0 + 1 ≤ R ^ δ :=
          (tendsto_atTop.mp (tendsto_rpow_atTop hδ)) (K0 + 1)
        rcases (eventually_atTop.1 h) with ⟨R1, uz⟩
        exact ⟨R1, uz⟩
      rcases hK0 with ⟨R1, uz⟩
      set R : ℝ := max (max R0 1) R1
      have t7 : R0 ≤ R := Qc (Qh _ _) (Qh _ _)
      have q1 : (1 : ℝ) ≤ R := Qc (Qo _ _) (Qh _ _)
      have mx : R1 ≤ R := Qo _ _
      have v6 : 0 < R := Qf (by norm_num : (0 : ℝ) < 1) q1
      have hRδ : K0 + 1 ≤ R ^ δ := uz R mx
      rcases a23 R t7 with ⟨z, g9, wc⟩
      have ev         :
          (P.eval z).re ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) := by
        have a4 : 0 < ‖Complex.exp (Polynomial.eval z P)‖ := by
          simp
        have a3  :
            ‖Complex.exp (Polynomial.eval z P)‖ ≤
              1 + ‖Complex.exp (Polynomial.eval z P)‖ := by
          linarith [norm_nonneg (Complex.exp (Polynomial.eval z P))]
        have m6 : Real.log ‖Complex.exp (Polynomial.eval z P)‖
            ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) :=
          Ql a4 a3
        have x1 : Real.log ‖Complex.exp (Polynomial.eval z P)‖ = (P.eval z).re := by
          simp [Complex.norm_exp]
        simpa [x1] using m6
      have eu :
          Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ ρ :=
        hC z
      have d9 : c * R ^ (P.natDegree : ℝ) ≤ C * (1 + R) ^ ρ := by
        have ra : c * R ^ P.natDegree ≤ (P.eval z).re := by
          simpa [c] using wc
        have oc : c * R ^ (P.natDegree : ℝ) ≤ (P.eval z).re := by
          simpa [Real.rpow_natCast, c] using ra
        have : c * R ^ (P.natDegree : ℝ) ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) :=
          oc.trans ev
        have : c * R ^ (P.natDegree : ℝ) ≤ C * (1 + ‖z‖) ^ ρ :=
          this.trans eu
        simpa [g9] using this
      have vt : (1 + R : ℝ) ≤ R * 2 := by linarith
      have wx : (1 + R : ℝ) ^ ρ ≤ (R * 2) ^ ρ :=
        Q5 (by linarith [v6.le]) vt hρ
      have hR2 : (R * 2) ^ ρ = R ^ ρ * (2 : ℝ) ^ ρ := by
        have t6 : 0 ≤ R := Qg v6
        have i0 : 0 ≤ (2 : ℝ) := by norm_num
        simpa [mul_assoc] using (QM t6 i0 (z := ρ))
      have bd : c * R ^ (P.natDegree : ℝ) ≤ C * (R ^ ρ * (2 : ℝ) ^ ρ) := by
        have := Qc d9 (Qa wx (Qg d4))
        simpa [hR2, mul_assoc, mul_left_comm, mul_comm] using this
      have dj : 0 < R ^ ρ := Qv v6 _
      have ux : (R ^ ρ : ℝ) ≠ 0 := QH dj
      have a2   :
          (c * R ^ (P.natDegree : ℝ)) / (R ^ ρ) ≤ C * (2 : ℝ) ^ ρ := by
        have h :=
            Qp bd (Qg dj)
        have a63 : (C * (R ^ ρ * (2 : ℝ) ^ ρ)) / (R ^ ρ) = C * (2 : ℝ) ^ ρ := by
          field_simp [ux]
        simpa [a63, mul_assoc, mul_left_comm, mul_comm] using h
      have zc : R ^ δ = R ^ (P.natDegree : ℝ) / R ^ ρ := by
        simpa [δ] using (Real.rpow_sub v6 (P.natDegree : ℝ) ρ)
      have uy : c * (R ^ δ) ≤ C * (2 : ℝ) ^ ρ := by
        have a65 : c * (R ^ δ) = (c * R ^ (P.natDegree : ℝ)) / (R ^ ρ) := by
          simp [zc, div_eq_mul_inv, mul_left_comm, mul_comm]
        simpa [a65] using a2
      have qe : R ^ δ ≤ K0 := by
        have : R ^ δ ≤ (C * (2 : ℝ) ^ ρ) / c := by
          refine (le_div_iff₀ yv).2 ?_
          simpa [mul_assoc, mul_left_comm, mul_comm] using uy
        simpa [K0] using this
      have : K0 + 1 ≤ K0 := Qc hRδ (Qc qe (le_rfl))
      exact (not_lt_of_ge this) (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 1))
    exact (Nat.le_floor_iff hρ).2 ej
theorem vcU {τ : ℝ} (hτ : 0 ≤ τ) (P : Polynomial ℂ)
    (g7     :
      ∃ C > 0, ∀ z : ℂ,
        ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)) :
    P.natDegree ≤ Nat.floor τ := by
  rcases g7 with ⟨C, d4, hC⟩
  have cn          :
      ∃ C > 0, ∀ z : ℂ,
        Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ τ :=
    Real.vca
      (f := λ z : ℂ ↦ Complex.exp (Polynomial.eval z P))
      (r := λ z : ℂ ↦ 1 + ‖z‖) d4 hτ
      (λ z ↦ by linarith [norm_nonneg z]) hC
  exact vdD (ρ := τ) hτ P cn
end Hadamard
end Complex
end
end
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.Hadamard
lemma vdF
    {f : ℂ → ℂ} (c4 : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    {B r : ℝ} (hrpos : 0 < r) (os : r ≤ B)
    (smallSet : Set (vab f (Set.univ : Set ℂ))) (hsmall_fin : smallSet.Finite)
    (hsmallSet :
      smallSet = {p : vab f (Set.univ : Set ℂ) | ‖vaa p‖ ≤ B})
    (b8         :
      let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
      let a : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
      r ∉ small.image a) :
    ∀ u : ℂ, ‖u‖ = r → f u ≠ 0 := by
  classical
  let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  let bad : Finset ℝ := small.image a
  have i1 : r ∉ bad := by
    simpa [bad, small, a] using b8
  have aq     :
      ∀ p : vab f (Set.univ : Set ℂ),
        ‖vaa p‖ ≤ B → r ≠ ‖vaa p‖ := by
    intro p si b7
    have kn : p ∈ small := by
      have aw : p ∈ smallSet := by
        simpa [hsmallSet] using si
      simpa [small] using (hsmall_fin.mem_toFinset.2 aw)
    have : r ∈ bad := Wo.2 ⟨p, kn, by simpa [a] using b7.symm⟩
    exact (i1 this).elim
  exact vdk (f := f) c4 hnot
    (B := B) (r := r) hrpos os aq
theorem vbW
    {f : ℂ → ℂ} {ρ τ : ℝ} {m : ℕ}
    (az : (m : ℝ) ≤ ρ) (hτ : ρ < τ) (f5 : τ < (m + 1 : ℝ))
    (hτ_nonneg : 0 ≤ τ)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (hsumτ : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ τ)) :
    let Sτ : ℝ :=
      ∑' p : vab f (Set.univ : Set ℂ), ‖vaa p‖⁻¹ ^ τ
    let Cprod : ℝ := vaS m τ Sτ
    ∀ {R r : ℝ}, 0 < R → 1 ≤ R → R ≤ r → r ≤ 2 * R →
      ∀ (smallSet : Set (vab f (Set.univ : Set ℂ)))
        (hsmall_fin : smallSet.Finite),
        smallSet =
            {p : vab f (Set.univ : Set ℂ) |
              ‖vaa p‖ ≤ 4 * R} →
        (let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : vab f (Set.univ : Set ℂ) → ℝ :=
          λ p ↦ ‖vaa p‖
         r ∉ small.image a) →
        (let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : vab f (Set.univ : Set ℂ) → ℝ :=
          λ p ↦ ‖vaa p‖
         (∑ p ∈ small, (1 : ℝ) * CartanBound.φ (r / a p)) ≤
          CartanBound.Cφ * (small.card : ℝ)) →
        ∀ u : ℂ, ‖u‖ = r →
          ‖(u ^ analyticOrderNatAt f 0 *
              vac m f (Set.univ : Set ℂ) u)⁻¹‖
            ≤ Real.exp (Cprod * (1 + r) ^ τ) := by
  classical
  intro Sτ Cprod R r hRpos bz hR_le_r f7 smallSet hsmall_fin
    hsmallSet b8 hr_phi u hur
  let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  let bad : Finset ℝ := small.image a
  have i1 : r ∉ bad := by
    simpa [bad, small, a] using b8
  have hr1 : (1 : ℝ) ≤ r := Qc bz hR_le_r
  have av : ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ ≤ 1 :=
    Complex.vee u (analyticOrderNatAt f 0) (by simpa [hur] using hr1)
  let fac : vab f (Set.univ : Set ℂ) → ℂ :=
    λ p ↦ vae m (u / vaa p)
  have h7   :
      HasProdLocallyUniformlyOn
        (λ   (p : vab f (Set.univ : Set ℂ)) (w : ℂ) ↦
          vae m (w / vaa p))
        (vac m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    vav (m := m) (f := f) h_sum
  have d3 :
      HasProd fac (vac m f (Set.univ : Set ℂ) u) :=
    h7.hasProd (by simp : u ∈ (Set.univ : Set ℂ))
  let ap : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  have : DecidablePred (λ p : vab f (Set.univ : Set ℂ) ↦ p ∈ small) :=
    Classical.decPred _
  let b : vab f (Set.univ : Set ℂ) → ℝ :=
    λ   p ↦
      if hp : p ∈ small then
        CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
      else
        (2 : ℝ) * (r / ap p) ^ τ
  have d8    : ∀ p, ‖(fac p)⁻¹‖ ≤ Real.exp (b p) := by
    intro p
    by_cases hp : p ∈ small
    · have oh      : r ≠ ap p := by
        intro b7
        have : r ∈ bad := by
          refine Wo.2 ⟨p, hp, ?_⟩
          simp [ap, a, b7]
        exact (i1 this).elim
      have wi : vaa p ≠ 0 := vao p
      have gw : (m : ℝ) ≤ τ := Qc az (Qg hτ)
      have xk    :
          ‖(vae m (u / vaa p))⁻¹‖
            ≤ Real.exp (CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)) := by
        simpa [ap] using
          (vdt (m := m) (τ := τ) (r := r)
              (u := u) (a := vaa p)
              (hur := hur) (ha := wi) (hr := by simpa [ap] using oh) gw)
      simpa [fac, b, hp] using xk
    · have sx     : (4 * R : ℝ) < ap p := by
        have : ¬ap p ≤ 4 * R := by
          intro a3
          have : p ∈ small := by
            have aw : p ∈ smallSet := by
              simpa [hsmallSet, ap] using a3
            simpa [small] using (hsmall_fin.mem_toFinset.2 aw)
          exact hp this
        exact QU this
      have m2 : ‖u / vaa p‖ ≤ (1 / 2 : ℝ) :=
        vbu (z := u) (a := vaa p)
          (R := 2 * R) (by nlinarith [hRpos]) (by rw [hur]; exact f7)
          (by nlinarith [sx])
      have dp : τ ≤ (m + 1 : ℝ) := Qg f5
      have a47  :
          ‖(vae m (u / vaa p))⁻¹‖ ≤
            Real.exp ((2 : ℝ) * (r / ap p) ^ τ) := by
        simpa [ap] using
          (vdC (m := m) (τ := τ) (r := r)
              (u := u) (a := vaa p)
              (hur := hur) (ha := vao p) (hz := m2) dp)
      simpa [fac, b, hp] using a47
  have yz    :
      ∀ s : Finset (vab f (Set.univ : Set ℂ)),
        (∑ p ∈ s, b p) ≤ Cprod * (1 + r) ^ τ := by
    intro s
    simpa [small, ap, b, Sτ, Cprod, a, hsmallSet] using
      (Complex.Hadamard.vgb (f := f) (m := m) (τ := τ) (R := R) (r := r)
        (hRpos := hRpos) (hrpos := Qf hRpos hR_le_r)
        (hR_le_r := hR_le_r) (hτ_nonneg := hτ_nonneg)
        (smallSet := smallSet) (hsmall_fin := hsmall_fin) (hsmallSet := hsmallSet)
        (hsumτ := hsumτ)
        (hr_phi := by
          simpa [small, a, one_mul] using hr_phi)
        s)
  have fi         :
      ‖(vac m f (Set.univ : Set ℂ) u)⁻¹‖ ≤
        Real.exp (Cprod * (1 + r) ^ τ) := by
    refine vcI
      (α := vab f (Set.univ : Set ℂ)) (fac := fac)
      (F := vac m f (Set.univ : Set ℂ) u)
      d3 (b := b) (B := Cprod * (1 + r) ^ τ) ?_ ?_
    · exact d8
    · intro s
      exact yz s
  have a0   :
      ‖(u ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ : Set ℂ) u)⁻¹‖
        =
      ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ *
        ‖(vac m f (Set.univ : Set ℂ) u)⁻¹‖ := by
    simp [mul_inv_rev, mul_comm]
  rw [a0]
  have :
      ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ *
          ‖(vac m f (Set.univ : Set ℂ) u)⁻¹‖
        ≤ 1 * Real.exp (Cprod * (1 + r) ^ τ) :=
    Qw av fi (by positivity) (by positivity)
  simpa using this
theorem vcA
    {f H : ℂ → ℂ} {ρ τ : ℝ} {m : ℕ} {Cf : ℝ}
    (az : (m : ℝ) ≤ ρ) (hτ : ρ < τ) (f5 : τ < (m + 1 : ℝ))
    (hτ_nonneg : 0 ≤ τ) (c4 : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (hsumτ : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ τ))
    (p0 : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Cf * (1 + ‖z‖) ^ τ))
    (j0      : ∀ z : ℂ,
      f z =
        H z * z ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ : Set ℂ) z) :
    let Sτ : ℝ :=
      ∑' p : vab f (Set.univ : Set ℂ), ‖vaa p‖⁻¹ ^ τ
    let Cprod : ℝ := vaS m τ Sτ
    ∀ {R r : ℝ}, 0 < R → 1 ≤ R → R ≤ r → r ≤ 2 * R → 0 < r →
      ∀ (smallSet : Set (vab f (Set.univ : Set ℂ)))
        (hsmall_fin : smallSet.Finite),
        smallSet =
            {p : vab f (Set.univ : Set ℂ) |
              ‖vaa p‖ ≤ 4 * R} →
        (let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : vab f (Set.univ : Set ℂ) → ℝ :=
          λ p ↦ ‖vaa p‖
         r ∉ small.image a) →
        (let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : vab f (Set.univ : Set ℂ) → ℝ :=
          λ p ↦ ‖vaa p‖
         (∑ p ∈ small, (1 : ℝ) * CartanBound.φ (r / a p)) ≤
          CartanBound.Cφ * (small.card : ℝ)) →
        ∀ u : ℂ, ‖u‖ = r → ‖H u‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
  classical
  intro Sτ Cprod R r hRpos bz hR_le_r f7 hrpos smallSet hsmall_fin
    hsmallSet b8 hr_phi u hur
  let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  let bad : Finset ℝ := small.image a
  have i1 : r ∉ bad := by
    simpa [bad, small, a] using b8
  have dh      :
      f u =
        H u * (u ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ : Set ℂ) u) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (j0 u)
  have tl : f u ≠ 0 := by
    have kd : r ≤ 4 * R := by nlinarith [f7, hRpos]
    exact vdF (f := f) c4 hnot
      (B := 4 * R) (r := r) hrpos kd smallSet hsmall_fin hsmallSet
      (by simpa [small, a] using b8) u hur
  have x8      :
      (u ^ analyticOrderNatAt f 0 *
        vac m f (Set.univ : Set ℂ) u) ≠ 0 := by
    intro yt
    have : f u = 0 := by simpa [yt] using dh
    exact tl this
  have hHu :
      H u =
        f u / (u ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ : Set ℂ) u) := by
    exact eq_div_of_mul_eq x8 (Eq.symm dh)
  have a48 : ‖f u‖ ≤ Real.exp (Cf * (1 + r) ^ τ) := by
    simpa [hur] using p0 u
  have mj       :
      ‖(u ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ : Set ℂ) u)⁻¹‖
        ≤ Real.exp (Cprod * (1 + r) ^ τ) := by
    simpa [Sτ, Cprod] using
      (vbW
        (f := f) (ρ := ρ) (τ := τ) (m := m)
        az hτ f5 hτ_nonneg h_sum hsumτ
        (R := R) (r := r) hRpos bz hR_le_r f7
        smallSet hsmall_fin hsmallSet
        (by simpa [small, a] using b8)
        (by simpa [small, a, one_mul] using hr_phi)
        u hur)
  have :
      ‖H u‖ ≤
        ‖f u‖ *
          ‖(u ^ analyticOrderNatAt f 0 *
            vac m f (Set.univ : Set ℂ) u)⁻¹‖ := by
    have :
        ‖H u‖ =
          ‖f u /
            (u ^ analyticOrderNatAt f 0 *
              vac m f (Set.univ : Set ℂ) u)‖ := by
      simp [hHu]
    simp [div_eq_mul_inv, norm_inv, this]
  have a0   :
      ‖f u‖ *
          ‖(u ^ analyticOrderNatAt f 0 *
            vac m f (Set.univ : Set ℂ) u)⁻¹‖
        ≤ Real.exp (Cf * (1 + r) ^ τ) * Real.exp (Cprod * (1 + r) ^ τ) :=
    Qw a48 mj (by positivity) (by positivity)
  have s8   :
      Real.exp (Cf * (1 + r) ^ τ) * Real.exp (Cprod * (1 + r) ^ τ)
        = Real.exp ((Cf + Cprod) * (1 + r) ^ τ) := by
    simp [Real.exp_add, add_mul, add_comm]
  have : ‖H u‖ ≤ Real.exp ((Cf + Cprod) * (1 + r) ^ τ) :=
    (this.trans a0).trans_eq s8
  have sa     :
      Real.exp ((Cf + Cprod) * (1 + r) ^ τ) ≤
        Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
    refine Qq.2 ?_
    have y4 : 0 ≤ (1 + r) ^ τ := by positivity
    nlinarith
  exact this.trans sa
theorem vcL {f H : ℂ → ℂ} {ρ τ : ℝ} {m : ℕ}
    (hρ : 0 ≤ ρ) (az : (m : ℝ) ≤ ρ) (hτ : ρ < τ) (f5 : τ < (m + 1 : ℝ))
    (hτ_nonneg : 0 ≤ τ) (c4 : Differentiable ℂ f) (d1 : Differentiable ℂ H)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (b6 : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    (j0      : ∀ z : ℂ,
      f z =
        H z * z ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ : Set ℂ) z) :
    ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
  rcases b6 with ⟨Cf, v9, hCf⟩
  have hsumτ :
      Summable (λ p : vab f (Set.univ : Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ τ) :=
    vaE (f := f) (ρ := ρ) (τ := τ)
      hρ hτ c4 hnot ⟨Cf, v9, hCf⟩
  let Sτ : ℝ := ∑' p : vab f (Set.univ : Set ℂ), ‖vaa p‖⁻¹ ^ τ
  have g8 : 0 ≤ Sτ := Zb λ _ ↦
    Qm (QG.2 (norm_nonneg _)) _
  let Cprod : ℝ := vaS m τ Sτ
  have o1 : 0 ≤ Cprod := by
    simpa [Cprod] using veP (m := m) (τ := τ) g8
  have p0 : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Cf * (1 + ‖z‖) ^ τ) :=
    Real.ved
      (f := f) (r := λ z : ℂ ↦ 1 + ‖z‖) (C := Cf) (ρ := ρ) (τ := τ)
      v9.le (λ z ↦ by linarith [norm_nonneg z]) (Qg hτ) hCf
  refine ⟨(Cf + Cprod + 10) * (3 : ℝ) ^ τ, by
    have h3τ : 0 < (3 : ℝ) ^ τ := by positivity
    nlinarith [v9, o1, h3τ], ?_⟩
  intro z
  let R : ℝ := max ‖z‖ 1
  have hRpos : 0 < R := Qf (by norm_num) (Qo _ _)
  have bz : (1 : ℝ) ≤ R := Qo _ _
  let smallSet : Set (vab f (Set.univ : Set ℂ)) :=
    {p | ‖vaa p‖ ≤ 4 * R}
  have hsmall_fin : smallSet.Finite := by
    have : Metric.closedBall (0 : ℂ) (4 * R) ⊆ (Set.univ : Set ℂ) := by simp
    simpa [smallSet] using
      (vat (f := f) (U := (Set.univ : Set ℂ))
        (B := 4 * R) this)
  let small : Finset (vab f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : vab f (Set.univ : Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  have p6 : ∀ p ∈ small, 0 < a p := by
    intro p hp
    exact Qi.2 (vao p)
  let bad : Finset ℝ := small.image a
  rcases CartanBound.vbL
      (s := small) (w := λ _ ↦ (1 : ℝ)) (a := a)
      (hw := by intro _ _; norm_num) (ha := p6) (bad := bad) (R := R) hRpos with
    ⟨r, ar, b8, hr_phi⟩
  have hR_le_r : R ≤ r := Qg ar.1
  have f7 : r ≤ 2 * R := ar.2
  have hrpos : 0 < r := Qf hRpos hR_le_r
  have pt      :
      ∀ u : ℂ, ‖u‖ = r → ‖H u‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
    simpa [Sτ, Cprod] using
      (vcA
        (f := f) (H := H) (ρ := ρ) (τ := τ) (m := m) (Cf := Cf)
        az hτ f5 hτ_nonneg c4 hnot h_sum hsumτ p0 j0
        (R := R) (r := r) hRpos bz hR_le_r f7 hrpos
        smallSet hsmall_fin (by rfl)
        (by simpa [small, a, bad] using b8)
        (by simpa [small, a, one_mul, Finset.sum_const, nsmul_eq_mul] using hr_phi))
  have c7 : z ∈ Metric.ball (0 : ℂ) r := by
    rw [QT, dist_zero_right]
    exact Q2 (Qh _ _) ar.1
  have i9 :
      ‖H z‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
    exact Complex.vcE d1 hrpos c7 pt
  have ot : 1 + r ≤ 3 * (1 + ‖z‖) := by
    exact Real.vcx (norm_nonneg z)
      (by simpa [R] using f7)
  have d9    :
      Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ)
        ≤ Real.exp (((Cf + Cprod + 10) * (3 : ℝ) ^ τ) * (1 + ‖z‖) ^ τ) := by
    have y4 : 0 ≤ (Cf + Cprod + 10) := by nlinarith [Qg v9, o1]
    exact Real.vdw y4 (by norm_num)
      (by linarith [Qg hrpos]) (by positivity) hτ_nonneg ot
  simpa [mul_assoc] using i9.trans d9
theorem vem {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (c4 : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (b6 : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            vac (Nat.floor ρ) f (Set.univ : Set ℂ) z := by
  set m : ℕ := Nat.floor ρ
  have h_sum :
      Summable (λ p : vab f (Set.univ : Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ (m + 1)) := by
    simpa [m] using
      (vaZ (f := f) (ρ := ρ)
        hρ c4 hnot b6)
  rcases vdu (m := m) (f := f) c4 hnot h_sum with
    ⟨H, d1, fs, j0⟩
  rcases Real.vaG hρ with
    ⟨τ, hτ, f5, hτ_nonneg, s6⟩
  have g1 : Nat.floor τ = m := by
    simpa [m] using s6
  have ob : τ < (m + 1 : ℝ) := by
    simpa [m] using f5
  have ft : τ < ((m + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using ob
  have az : (m : ℝ) ≤ ρ := by
    have := ZO hρ
    simpa [m] using this
  have o0 :
      ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) :=
    vcL (f := f) (H := H) (ρ := ρ) (τ := τ)
      (m := m) hρ az hτ f5 hτ_nonneg c4 d1 hnot h_sum b6 j0
  have z7 :
      ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (m + 1)) := by
    exact Real.vdc
      (f := H) (r := λ z : ℂ ↦ 1 + ‖z‖)
      (λ z ↦ by linarith [norm_nonneg z]) ft o0
  rcases vdq (H := H) (n := m + 1)
      d1 fs z7 with
    ⟨P, hPn, hHP⟩
  have zf    : P.natDegree ≤ m := by
    have g7     :
        ∃ C > 0, ∀ z : ℂ,
          ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
      rcases o0 with ⟨C, d4, hC⟩
      exact ⟨C, d4, λ z ↦ by simpa [hHP z] using (hC z)⟩
    have := vcU hτ_nonneg P g7
    simpa [g1] using this
  refine ⟨P, ?_, ?_⟩
  · have : P.degree ≤ m := Polynomial.degree_le_of_natDegree_le zf
    simpa [m] using this
  · intro z
    have hH' : H z = Complex.exp (Polynomial.eval z P) := by simpa using (hHP z)
    simpa [hH', mul_assoc, mul_left_comm, mul_comm, m] using (j0 z)
end Complex.Hadamard
end
end
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.Hadamard
def vaP (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
    Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
  ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))
namespace vaP
theorem differentiable {ρ : ℝ} {f : ℂ → ℂ} (h : vaP ρ f) :
    Differentiable ℂ f :=
  h.1
theorem exists_bound {ρ ε : ℝ} {f : ℂ → ℂ} (h : vaP ρ f)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε
theorem vdZ {ρ τ : ℝ} {f : ℂ → ℂ} (h : vaP ρ f)
    (hτ : ρ < τ) (hτ_nonneg : 0 ≤ τ) :
    ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ := by
  rcases h.exists_bound (XB.2 hτ) with ⟨C, d4, hC⟩
  have a5 : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
    intro z
    simpa [ZR] using (hC z)
  exact Real.vca (f := f)
    (r := λ z : ℂ ↦ 1 + ‖z‖) d4 hτ_nonneg
    (λ z ↦ by linarith [norm_nonneg z]) a5
theorem vcW {ρ : ℝ} {f : ℂ → ℂ}
    (h : vaP ρ f) (hρ : 0 ≤ ρ) (hnot : ∃ z : ℂ, f z ≠ 0) :
    Summable (λ p : vab f (Set.univ : Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  rcases Real.vaG hρ with
    ⟨τ, hτ, _hτ_lt, hτ_nonneg, g1⟩
  have s5 :
      ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    h.vdZ hτ hτ_nonneg
  have gh :=
    vaZ
      (f := f) (ρ := τ) hτ_nonneg h.differentiable hnot s5
  simpa [g1] using gh
end vaP
theorem veu {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (u6 : vaP ρ f) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            vac (Nat.floor ρ) f (Set.univ : Set ℂ) z := by
  classical
  let c4 : Differentiable ℂ f := u6.differentiable
  set m : ℕ := Nat.floor ρ
  rcases Real.vaG hρ with
    ⟨τ, hτ, f5, hτ_nonneg, s6⟩
  have g1 : Nat.floor τ = m := by
    simpa [m] using s6
  have s5 :
      ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    u6.vdZ hτ hτ_nonneg
  rcases vem (f := f) (ρ := τ) hτ_nonneg
      c4 hnot s5 with
    ⟨P, t1, f2⟩
  refine ⟨P, ?_, ?_⟩
  · simpa [m, g1] using t1
  · intro z
    simpa [m, g1] using f2 z
end Complex.Hadamard
end
end
section
namespace Polynomial
theorem vhn (P : ℂ[X]) (z : ℂ) :
    logDeriv (λ w : ℂ ↦ Complex.exp (Polynomial.eval w P)) z =
      Polynomial.eval z P.derivative := by
  have j6     :
      deriv (λ w : ℂ ↦ Complex.exp (Polynomial.eval w P)) z =
        Complex.exp (Polynomial.eval z P) * Polynomial.eval z P.derivative := by
    simpa [Function.comp_def, mul_comm] using
      ((Complex.hasDerivAt_exp (Polynomial.eval z P)).comp z (P.hasDerivAt z)).deriv
  rw [logDeriv_apply, j6]
  field_simp [ZY (Polynomial.eval z P)]
end Polynomial
end
section
namespace Erdos985.Analytic.HadamardAux
open Complex.Hadamard
variable {f : ℂ → ℂ}
lemma vhT (hf : Differentiable ℂ f) (p : vab f Set.univ) :
    f (vaa p) = 0 := by
  have h := vbm p
  rw [vaw hf] at h
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by exact_mod_cast h)
noncomputable def viL (hf : Differentiable ℂ f) (p : vab f Set.univ) :
    {ρ : ℂ // f ρ = 0} :=
  ⟨vaa p, vhT hf p⟩
lemma vfZ {E : Type*} [NormedAddCommGroup E]
    (hf : Differentiable ℂ f) (i6 : f 0 ≠ 0) (g : ℂ → E) {a : E}
    (h : HasSum (λ p : vab f Set.univ ↦ g (vaa p)) a) :
    HasSum (λ ρ : {ρ : ℂ // f ρ = 0} ↦ analyticOrderNatAt f ρ • g ρ) a := by
  classical
  set π := viL hf
  have h' := (Equiv.sigmaFiberEquiv π).hasSum_iff.mpr h
  refine h'.sigma λ ρ ↦ ?_
  have te : ∀ p, π p = ρ ↔ p ∈ vad f (ρ : ℂ) := by
    intro p
    rw [vai]
    simp [π, viL, Subtype.ext_iff]
  let _ : Fintype {p // π p = ρ} :=
    Fintype.subtype (vad f (ρ : ℂ)) (λ p ↦ (te p).symm)
  have j8 : (ρ : ℂ) ≠ 0 := λ h0 ↦ i6 (by simpa [h0] using ρ.2)
  have g6 : Fintype.card {p // π p = ρ} = analyticOrderNatAt f ρ := by
    rw [← vaA hf j8]
    exact Fintype.card_of_subtype _ (λ p ↦ (te p).symm)
  have hc : ∀ c : {p // π p = ρ},
      g (vaa ((Equiv.sigmaFiberEquiv π) ⟨ρ, c⟩)) = g ρ := by
    intro c
    have : vaa c.1 = ρ := congrArg Subtype.val c.2
    simp [Equiv.sigmaFiberEquiv_apply, this]
  simp only [Function.comp_def, hc]
  rw [← g6]
  convert hasSum_fintype (λ _ : {p // π p = ρ} ↦ g ρ) using 1
  simp
lemma vfR (hf : Differentiable ℂ f) (i6 : f 0 ≠ 0)
    (b6 : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    vaP 1 f := by
  obtain ⟨C, hC⟩ := b6
  have d4 : 0 < C := by
    have h0 := hC 0
    simp only [norm_zero, mul_zero, zero_mul, Real.exp_zero, mul_one] at h0
    exact Qf (Qi.2 i6) h0
  refine ⟨hf, λ ε hε ↦ ?_⟩
  refine ⟨|Real.log C| + C * (1 + 1 / ε) + 1, by positivity, λ z ↦ ?_⟩
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have h1 : 1 ≤ 1 + r := by linarith
  set Y := (1 + r) ^ ((1 : ℝ) + ε)
  have hA : 1 + r ≤ Y := Real.self_le_rpow_of_one_le h1 (by linarith)
  have hB : 1 ≤ Y := Qc h1 hA
  have b2 : Real.log (r + 2) ≤ 1 + (1 + r) ^ ε / ε := by
    have h4 : Real.log (r + 2) ≤ Real.log 2 + Real.log (1 + r) := by
      rw [← Qu (by norm_num) (by linarith)]
      exact Ql (by linarith) (by nlinarith)
    have h2 : Real.log 2 ≤ 1 := by have := Zd; linarith
    have h3 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 1 + r) hε
    linarith
  have a0 : (1 + r) * (1 + r) ^ ε = Y := by
    simp only [Y]
    rw [Zf (by linarith), ZF]
  have e1 : Real.log C ≤ |Real.log C| * Y :=
    Qc (le_abs_self _) (ZL (Z6 _) hB)
  have e2 : C * r * Real.log (r + 2) ≤ C * (1 + 1 / ε) * Y := by
    calc C * r * Real.log (r + 2) ≤ C * (1 + r) * (1 + (1 + r) ^ ε / ε) := by
          gcongr
          · exact Qs (by linarith)
          · linarith
      _ = C * ((1 + r) + ((1 + r) * (1 + r) ^ ε) / ε) := by ring
      _ = C * ((1 + r) + Y / ε) := by rw [a0]
      _ ≤ C * (Y + Y / ε) := by gcongr
      _ = C * (1 + 1 / ε) * Y := by ring
  calc ‖f z‖ ≤ C * Real.exp (C * r * Real.log (r + 2)) := hC z
    _ = Real.exp (Real.log C + C * r * Real.log (r + 2)) := by
      rw [Real.exp_add, Zs d4]
    _ ≤ Real.exp ((|Real.log C| + C * (1 + 1 / ε) + 1) * Y) := by
      gcongr
      have : (|Real.log C| + C * (1 + 1 / ε) + 1) * Y
          = |Real.log C| * Y + C * (1 + 1 / ε) * Y + Y := by ring
      rw [this]
      linarith
end Erdos985.Analytic.HadamardAux
end
section
namespace Erdos985.Analytic
open Complex.Hadamard HadamardAux
theorem vcM {f : ℂ → ℂ} (hf : Differentiable ℂ f) (i6 : f 0 ≠ 0)
    (b6 : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    (∀ ε : ℝ, 0 < ε → Summable λ ρ : {ρ : ℂ // f ρ = 0} ↦
        (analyticOrderNatAt f ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + ε)) ∧
    ∃ b : ℂ, ∀ z : ℂ, f z ≠ 0 →
      Summable (λ ρ : {ρ : ℂ // f ρ = 0} ↦
        (analyticOrderNatAt f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)) ∧
      deriv f z / f z = b + ∑' ρ : {ρ : ℂ // f ρ = 0},
        (analyticOrderNatAt f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) := by
  have kq := vfR hf i6 b6
  have hnot : ∃ z, f z ≠ 0 := ⟨0, i6⟩
  have ab : Summable (λ p : vab f Set.univ ↦
      ‖vaa p‖⁻¹ ^ (2 : ℕ)) := by
    simpa [X7] using kq.vcW (by norm_num) hnot
  constructor
  · intro ε hε
    obtain ⟨C', w0, b2⟩ :=
      kq.vdZ (τ := 1 + ε / 2) (by linarith) (by linarith)
    have hs := vaE (τ := 1 + ε)
      (by linarith) (by linarith) hf hnot ⟨C', w0, b2⟩
    have hW := vfZ hf i6 (λ x : ℂ ↦ ‖x‖⁻¹ ^ (1 + ε)) hs.hasSum
    refine hW.summable.congr λ ρ ↦ ?_
    simp [nsmul_eq_mul, Real.inv_rpow (norm_nonneg _), div_eq_mul_inv]
  · obtain ⟨P, t1, f2⟩ :=
      veu (by norm_num : (0 : ℝ) ≤ 1) hnot kq
    refine ⟨P.coeff 1, λ z hz ↦ ?_⟩
    have m2 : ∀ p : vab f Set.univ, z ≠ vaa p :=
      λ p h ↦ hz (h ▸ vhT hf p)
    have hS := vaM ab m2
    have hW := vfZ hf i6 (λ x : ℂ ↦ 1 / (z - x) + 1 / x) hS.hasSum
    simp only [nsmul_eq_mul] at hW
    refine ⟨hW.summable, ?_⟩
    rw [hW.tsum_eq]
    have h0 : analyticOrderNatAt f 0 = 0 := by
      by_contra h
      exact i6 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    set G : ℂ → ℂ := vac 1 f Set.univ with hG
    have mf : f = λ w ↦ Complex.exp (Polynomial.eval w P) * G w := by
      funext w
      simpa [h0, G, X7] using f2 w
    have iq : DifferentiableAt ℂ (λ w : ℂ ↦ Complex.exp (Polynomial.eval w P)) z :=
      (P.differentiable.differentiableAt (x := z)).cexp
    have vh : G z ≠ 0 := vbk 1 f ab m2
    have hGd : DifferentiableAt ℂ G z := vcz 1 f ab z
    have hP1 : Polynomial.eval z P.derivative = P.coeff 1 := by
      have yu : P.degree ≤ 1 := by simpa [X7] using t1
      rw [Polynomial.eq_X_add_C_of_degree_le_one yu]
      simp
    have hL : logDeriv f z = logDeriv (λ w : ℂ ↦ Complex.exp (Polynomial.eval w P) * G w) z := by
      conv_lhs => rw [mf]
    rw [← logDeriv_apply, hL, logDeriv_mul (f := λ w : ℂ ↦ Complex.exp (Polynomial.eval w P)) (g := G) z
        (ZY _) vh iq hGd,
      Polynomial.vhn, hP1,
      vbA ab m2]
end Erdos985.Analytic
end
section
open Complex MeasureTheory Set
namespace Erdos985.Analytic.PerronKernel
noncomputable def cesaro (t : ℝ) : ℂ := ((max 0 (1 - t) : ℝ) : ℂ)
lemma vhp : Continuous cesaro := by
  unfold cesaro; fun_prop
lemma vfJ {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    cesaro t = indicator (Ioc 0 1) (λ _ ↦ 1 : ℝ → ℂ) t
      - indicator (Ioc 0 1) (λ t ↦ (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold cesaro
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    rw [Q3 hm, Q3 hm, cpow_one, ZK (by linarith)]
    push_cast; ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := λ h ↦ h1 h.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, Zx (by linarith)]
    simp
lemma vfB {s : ℂ} (hs : 0 < s.re) : HasMellin cesaro s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h
  have r3 : s ≠ 0 := by rintro rfl; simp at hs
  have u5 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have j1 : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rw [j1] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (λ t ht ↦ ?_) measurableSet_Ioi
    simp only [vfJ ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (λ t ht ↦ ?_)
    simp only [vfJ ht]
lemma denom_ne_zero (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) ≠ 0 := by
  have h0 : ((c : ℂ) + t * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : ((c : ℂ) + t * I + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact QL h0 h1
lemma viA (c : ℝ) (hc : 0 < c) (t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
  have hs : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have u5 : ‖(c : ℂ) + t * I‖ ^ 2 ≤ ‖(c : ℂ) + t * I + 1‖ ^ 2 := by
    rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have so : ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) Xp).1 u5
  rw [norm_mul]
  calc min (c ^ 2) 1 * (1 + t ^ 2) ≤ c ^ 2 + t ^ 2 := by
        rcases Zn (c ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith [Qx t]
        · rw [min_eq_right h]; linarith
    _ = ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I‖ := by rw [← hs]; ring
    _ ≤ _ := Qa so (norm_nonneg _)
lemma vgF (c : ℝ) (hc : 0 < c) :
    Continuous λ t : ℝ ↦ 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  by
  have h1 : Continuous λ t : ℝ ↦ ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := by
    have h0 : Continuous λ t : ℝ ↦ (c : ℂ) + t * I :=
      Qd.add (continuous_ofReal.mul Qd)
    exact h0.mul (h0.add Qd)
  exact Continuous.div (f := λ _ ↦ (1:ℂ)) Qd h1 (denom_ne_zero c hc)
lemma vde (c : ℝ) (hc : 0 < c) :
    Integrable λ t : ℝ ↦ 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := XE (by positivity) ZV
  refine Xo ((integrable_inv_one_add_sq).const_mul (min (c ^ 2) 1)⁻¹)
    (vgF c hc).aestronglyMeasurable (Qe λ t ↦ ?_)
  rw [norm_div, norm_one]
  have h := viA c hc t
  have a4 : 0 < min (c ^ 2) 1 * (1 + t ^ 2) := by positivity
  calc 1 / ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ ≤ 1 / (min (c ^ 2) 1 * (1 + t ^ 2)) :=
        Qy a4 h
    _ = (min (c ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := by rw [one_div, We]
theorem vfl (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) := by
  have bc : ∀ t : ℝ, mellin cesaro ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := λ t ↦
    (vfB (s := (c : ℂ) + t * I) (by simpa using hc)).2
  have n3 : MellinConvergent cesaro (c : ℂ) := (vfB (by simpa using hc)).1
  have ds : VerticalIntegrable (mellin cesaro) c := by
    unfold VerticalIntegrable
    simp_rw [bc]
    exact vde c hc
  have c0 := mellinInv_mellin_eq (E := ℂ) c cesaro (x := 1 / y) (by positivity) n3 ds
    vhp.continuousAt
  have hint : (∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / y : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin cesaro ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [bc t, smul_eq_mul, ofReal_div, ofReal_one, one_div (y : ℂ),
      inv_cpow_ofReal_nonneg hy.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at c0
  rw [ZC] at c0
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at c0
  exact c0
end Erdos985.Analytic.PerronKernel
end
section
open Complex MeasureTheory Set Filter
namespace Erdos985.Analytic.PerronKernel
theorem vgL (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 2 * Real.pi * (if 1 ≤ y then 1 - 1 / y else 0) := by
  have h := vfl y c hy hc
  have r4 : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Zp; exact QL Xp (ofReal_ne_zero.2 this.ne')
  have h' : (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = 2 * Real.pi * ((max 0 (1 - 1 / y) : ℝ) : ℂ) := by
    rw [← h, ← mul_assoc, Z5 r4, one_mul]
  rw [h']
  congr 1
  split_ifs with h1
  · rw [ZK (by rw [QX, Zi hy]; exact h1)]
  · rw [Zx (by
      rw [sub_nonpos, le_div_iff₀ hy]; linarith)]
noncomputable def K (c y t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
lemma vje (c y t : ℝ) (hy : 0 < y) :
    ‖K c y t‖ = y ^ c * ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  unfold K
  rw [Xb, norm_mul, Ze hy]
  simp
lemma vhj (c y : ℝ) (hc : 0 < c) (hy : 0 < y) : Integrable (K c y) := by
  have b4 : Continuous (K c y) := by
    unfold K
    have h0 : Continuous λ t : ℝ ↦ (c : ℂ) + t * I :=
      Qd.add (continuous_ofReal.mul Qd)
    have h1 : Continuous λ t : ℝ ↦ ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      h0.mul (h0.add Qd)
    exact (h0.const_cpow (Or.inl (ofReal_ne_zero.2 hy.ne'))).div h1 (denom_ne_zero c hc)
  refine Xo ((vde c hc).norm.const_mul (y ^ c))
    b4.aestronglyMeasurable (Qe λ t ↦ ?_)
  rw [vje c y t hy]
lemma vie (c y : ℝ) (hy : 0 < y) :
    ∫ t : ℝ, ‖K c y t‖ = y ^ c * ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  simp_rw [vje c y _ hy]
  rw [integral_const_mul]
lemma viQ (a : ℕ → ℂ) (c t : ℝ) (N n : ℕ) (hN : 1 ≤ N) :
    LSeries.term a ((c : ℂ) + t * I) n * ((N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = if n = 0 then 0 else a n * K c ((N : ℝ) / n) t := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold K
    have b5 : (0 : ℝ) < n := Xk.2 (Zo hn)
    have hnc : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv ((N : ℝ) : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg b5.le, ofReal_natCast,
      ofReal_natCast]
    field_simp
theorem vhU (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (ha : Summable λ n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ c) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, a n * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
          / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  set C := ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ with hC
  have vo : 0 ≤ C := Z1 λ _ ↦ norm_nonneg _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have a4 : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := λ n hn ↦
    div_pos hN0 (Xk.2 (Zo hn))
  let G : ℕ → ℝ → ℂ := λ n t ↦ if n = 0 then 0 else a n * K c ((N : ℝ) / n) t
  have vg : ∀ n, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]; exact (vhj c _ hc (a4 n hn)).const_mul _
  have qi : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * (((N : ℝ) / n) ^ c * C) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul, vie c _ (a4 n hn)]
  have c3 : Summable λ n ↦ ∫ t, ‖G n t‖ := by
    refine QD (λ n ↦ Z1 λ _ ↦ norm_nonneg _)
      (λ n ↦ ?_) (ha.mul_left ((N : ℝ) ^ c * C))
    rw [qi]
    split_ifs with hn
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ c := QB (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hN0.le (Qj n)]
      apply Q8
      ring
  have mf   : (λ t : ℝ ↦ LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) = λ t ↦ ∑' n, G n t := by
    funext t
    rw [Q1, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact viQ a c t N n hN
  have zk : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ (N : ℝ) / n then 1 - 1 / ((N : ℝ) / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      unfold K
      rw [vgL _ c (a4 n hn) hc]
  rw [mf, ← Zt vg c3]
  simp_rw [zk]
  rw [tsum_eq_sum (s := Finset.Ioo 0 N), QO]
  · refine Zw rfl λ n hn ↦ ?_
    rw [Finset.mem_Ioo] at hn
    have b5 : n ≠ 0 := by omega
    have a3 : 1 ≤ (N : ℝ) / n := by
      rw [Xy (Xk.2 (by omega))]; exact_mod_cast hn.2.le
    simp only [b5, a3, ↓reduceIte]
    have r4 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Zp.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast b5
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Ioo] at hn
    by_cases b5 : n = 0
    · simp [b5]
    · simp only [b5, ↓reduceIte]
      have hnN : N ≤ n := by omega
      rcases eq_or_lt_of_le hnN with h | h
      · subst h
        have hNc : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast b5
        simp [div_self (show (N : ℝ) ≠ 0 by exact_mod_cast b5)]
      · have c5 : ¬ 1 ≤ (N : ℝ) / n := by
          rw [not_le, div_lt_one (Xk.2 (by omega))]; exact_mod_cast h
        simp [c5]
end Erdos985.Analytic.PerronKernel
end
section
open Complex MeasureTheory Set Filter Topology
namespace Erdos985.Analytic.PerronKernel
noncomputable def ver (w : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-w) / (w * (w + 1)) - 1 / w + (t : ℂ) / (1 + w)
noncomputable def vdn (w : ℂ) (t : ℝ) : ℂ := if t ≤ 1 then ver w t else 0
lemma viU (w : ℂ) (k4 : w ≠ 0) (i3 : w ≠ -1) : ver w 1 = 0 := by
  have h1 : w + 1 ≠ 0 := λ h ↦ i3 (X1 h)
  have h2 : 1 + w ≠ 0 := by rwa [add_comm]
  unfold ver
  simp only [ofReal_one, one_cpow]
  field_simp
  ring
lemma vfI (w : ℂ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    vdn w t = (1 / (w * (w + 1))) • indicator (Ioc 0 1) (λ t ↦ (t : ℂ) ^ (-w) : ℝ → ℂ) t
      - (1 / w) • indicator (Ioc 0 1) (λ _ ↦ 1 : ℝ → ℂ) t
      + (1 / (1 + w)) • indicator (Ioc 0 1) (λ t ↦ (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold vdn ver
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    simp only [h1, ↓reduceIte]
    rw [Q3 hm, Q3 hm, Q3 hm, cpow_one]
    simp only [smul_eq_mul]
    ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := λ h ↦ h1 h.2
    simp only [h1, ↓reduceIte]
    rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm]
    simp
lemma vfE {s w : ℂ} (hs : 0 < s.re) (hsw : w.re < s.re) (k4 : w ≠ 0)
    (i3 : w ≠ -1) : HasMellin (vdn w) s (1 / ((s - w) * s * (s + 1))) := by
  have hA := hasMellin_cpow_Ioc (-w) (s := s) (by simp; linarith)
  have hB := hasMellin_one_Ioc hs
  have hC := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hA' := hasMellin_const_smul hA.1 (1 / (w * (w + 1)))
  have hB' := hasMellin_const_smul hB.1 (1 / w)
  have w0 := hasMellin_const_smul hC.1 (1 / (1 + w))
  have oa := hasMellin_sub hA'.1 hB'.1
  have h := hasMellin_add oa.1 w0.1
  rw [oa.2, hA'.2, hB'.2, w0.2, hA.2, hB.2, hC.2] at h
  have r3 : s ≠ 0 := by rintro rfl; simp at hs
  have u5 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have b76 : s - w ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have b68 : s + -w ≠ 0 := by rwa [← sub_eq_add_neg]
  have h1 : w + 1 ≠ 0 := λ h ↦ i3 (X1 h)
  have h2 : 1 + w ≠ 0 := by rwa [add_comm]
  have j1 : (1 / (w * (w + 1))) • (1 / (s + -w)) - (1 / w) • (1 / s)
      + (1 / (1 + w)) • (1 / (s + 1)) = 1 / ((s - w) * s * (s + 1)) := by
    simp only [smul_eq_mul, ← sub_eq_add_neg]
    field_simp
    ring
  rw [j1] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (λ t ht ↦ ?_) measurableSet_Ioi
    simp only [vfI w ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (λ t ht ↦ ?_)
    simp only [vfI w ht]
lemma vgT (w : ℂ) (k4 : w ≠ 0) (i3 : w ≠ -1) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (vdn w) x₀ := by
  set a := min (x₀ / 2) (1 / 2) with ha
  have f4 : 0 < a := XE (by positivity) (by norm_num)
  have ha1 : a ≤ 1 := (ZJ _ _).trans (by norm_num)
  have hax : a < x₀ := (ZS _ _).trans_lt (by linarith)
  let g : ℝ → ℂ := λ t ↦ if t ≤ 1 then ver w (max t a) else 0
  have hE : Continuous λ t : ℝ ↦ ver w (max t a) := by
    have hm : Continuous λ t : ℝ ↦ max t a := ZZ.max Qd
    have a7 : Continuous λ t : ℝ ↦ ((max t a : ℝ) : ℂ) ^ (-w) := by
      refine continuous_iff_continuousAt.2 λ t ↦ ?_
      refine ContinuousAt.cpow (continuous_ofReal.comp hm).continuousAt continuousAt_const ?_
      exact ofReal_mem_slitPlane.2 (Qf f4 (Qo _ _))
    unfold ver
    exact ((a7.div_const _).sub Qd).add
      ((continuous_ofReal.comp hm).div_const _)
  have hg : Continuous g := by
    refine continuous_if_le ZZ Qd hE.continuousOn
      Qd.continuousOn (λ t ht ↦ ?_)
    rw [ht, Zx ha1]
    exact viU w k4 i3
  have df : g =ᶠ[𝓝 x₀] vdn w := by
    filter_upwards [Ioi_mem_nhds hax] with t ht
    simp only [g, vdn, Zx (Qg (mem_Ioi.1 ht))]
  exact hg.continuousAt.congr df
lemma vfw (c : ℝ) (hc : 0 < c) (w : ℂ) (hw : w.re < c) :
    Integrable λ t : ℝ ↦
      1 / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hδ : 0 < c - w.re := by linarith
  have f1 : ∀ t : ℝ, ((c : ℂ) + t * I - w) ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have b4    : Continuous λ t : ℝ ↦
      1 / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
    have h0 : Continuous λ t : ℝ ↦ (c : ℂ) + t * I :=
      Qd.add (continuous_ofReal.mul Qd)
    have h1 : Continuous λ t : ℝ ↦
        ((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      ((h0.sub Qd).mul h0).mul (h0.add Qd)
    refine Continuous.div (f := λ _ ↦ (1:ℂ)) Qd h1 (λ t ↦ ?_)
    rw [mul_assoc]
    exact QL (f1 t) (denom_ne_zero c hc t)
  refine Xo ((vde c hc).norm.const_mul (c - w.re)⁻¹)
    b4.aestronglyMeasurable (Qe λ t ↦ ?_)
  have bj : c - w.re ≤ ‖(c : ℂ) + t * I - w‖ := by
    have := Xd ((c : ℂ) + t * I - w); simpa using this
  rw [mul_assoc, norm_div, norm_div, norm_one, norm_mul]
  rw [← XT, ← one_div (c - w.re)]
  exact Qb (Qy hδ bj)
    (one_div_nonneg.2 (norm_nonneg _))
theorem vgY (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w.re < c)
    (k4 : w ≠ 0) (i3 : w ≠ -1) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (x : ℂ) ^ w / (w * (w + 1)) - 1 / w + (x : ℂ) ^ (-1 : ℂ) / (1 + w) := by
  have a1 : 0 < x := by linarith
  have bc : ∀ t : ℝ, mellin (vdn w) ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := λ t ↦
    (vfE (s := (c : ℂ) + t * I) (by simpa using hc) (by simpa using hw) k4 i3).2
  have n3 : MellinConvergent (vdn w) (c : ℂ) :=
    (vfE (by simpa using hc) (by simpa using hw) k4 i3).1
  have ds : VerticalIntegrable (mellin (vdn w)) c := by
    unfold VerticalIntegrable
    simp_rw [bc]
    exact vfw c hc w hw
  have c0 := mellinInv_mellin_eq (E := ℂ) c (vdn w) (x := 1 / x) (by positivity) n3 ds
    (vgT w k4 i3 (by positivity))
  have hint : (∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / x : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin (vdn w) ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [bc t, smul_eq_mul, ofReal_div, ofReal_one, one_div (x : ℂ),
      inv_cpow_ofReal_nonneg a1.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at c0
  rw [ZC] at c0
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at c0
  rw [c0]
  have a3 : 1 / x ≤ 1 := by rw [Zi a1]; exact hx
  unfold vdn ver
  simp only [a3, ↓reduceIte]
  rw [ofReal_div, ofReal_one, one_div (x : ℂ), inv_cpow_ofReal_nonneg a1.le, cpow_neg, inv_inv,
    cpow_neg_one]
end Erdos985.Analytic.PerronKernel
end
section
open Complex MeasureTheory Set Filter Topology
namespace Erdos985.Analytic.PerronAux
lemma vgP {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((y⁻¹ : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s := by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hy.le]; exact Xl.symm),
    cpow_neg, inv_inv]
theorem vhK {f : ℝ → ℂ} {F : ℂ → ℂ} {y c : ℝ} (hy : 0 < y)
    (hf : MellinConvergent f c) (hF : ∀ t : ℝ, mellin f (c + t * I) = F (c + t * I))
    (vj : Integrable λ t : ℝ ↦ F (c + t * I)) (hfc : ContinuousAt f y⁻¹) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) * F (c + t * I)
      = f y⁻¹ := by
  have hV : VerticalIntegrable (mellin f) c := by
    unfold VerticalIntegrable
    simp_rw [hF]; exact vj
  have := mellinInv_mellin_eq c f (Wf.2 hy) hf hV hfc
  rw [← this, mellinInv]
  simp_rw [hF, vgP hy, smul_eq_mul]
  rw [ZC]
  push_cast; ring
lemma vfi {h : ℝ → ℂ} {t : ℝ} (ht : 0 < t) (hh : ContinuousAt h t)
    (h1 : t = 1 → h 1 = 0) : ContinuousAt (indicator (Ioc 0 1) h) t := by
  rcases lt_trichotomy t 1 with h' | rfl | h'
  · refine hh.congr ?_
    filter_upwards [Ioo_mem_nhds ht h'] with u hu
    rw [Q3 (show u ∈ Ioc (0:ℝ) 1 from ⟨hu.1, hu.2.le⟩)]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (hh.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ioc_mem_nhdsLE (show (0:ℝ) < 1 by norm_num)] with u hu
      rw [Q3 hu]
    · have : ContinuousWithinAt (λ _ : ℝ ↦ (0 : ℂ)) (Ici 1) 1 := continuousWithinAt_const
      refine this.congr_of_eventuallyEq ?_ (by simp [h1 rfl])
      filter_upwards [self_mem_nhdsWithin] with u hu
      rcases eq_or_lt_of_le (show (1:ℝ) ≤ u from hu) with rfl | f0
      · simp [h1 rfl]
      · rw [indicator_of_notMem (λ hm : u ∈ Ioc (0:ℝ) 1 ↦ absurd hm.2 (not_le.2 f0))]
  · refine continuousAt_const.congr (f := λ _ ↦ (0:ℂ)) ?_
    filter_upwards [Ioi_mem_nhds h'] with u hu
    rw [indicator_of_notMem (λ hm : u ∈ Ioc (0:ℝ) 1 ↦ absurd hm.2 (not_le.2 (show 1 < u from hu)))]
noncomputable def P (a : ℂ) : ℝ → ℂ := indicator (Ioc 0 1) (λ t : ℝ ↦ (t : ℂ) ^ a)
lemma veh (a : ℂ) {s : ℂ} (hs : 0 < s.re + a.re) : HasMellin (P a) s (1 / (s + a)) :=
  hasMellin_cpow_Ioc a hs
lemma vhZ (α β γ a b d : ℂ) {s : ℂ} (ha : 0 < s.re + a.re) (hb : 0 < s.re + b.re)
    (hd : 0 < s.re + d.re) :
    HasMellin (indicator (Ioc 0 1) (λ t : ℝ ↦ α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d)) s (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d))) := by
  have e : indicator (Ioc 0 1) (λ t : ℝ ↦ α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d) = λ t ↦ (α • P a t + β • P b t) + γ • P d t := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1 <;> simp [P, ht]
  rw [e]
  have h1 := veh a ha
  have h2 := veh b hb
  have h3 := veh d hd
  have k1 := hasMellin_const_smul h1.1 α
  have k2 := hasMellin_const_smul h2.1 β
  have k3 := hasMellin_const_smul h3.1 γ
  have k12 := hasMellin_add k1.1 k2.1
  have k := hasMellin_add k12.1 k3.1
  refine ⟨k.1, ?_⟩
  rw [k.2, k12.2, k1.2, k2.2, k3.2, h1.2, h2.2, h3.2]
  simp [smul_eq_mul]
lemma viq (a : ℂ) (ha : -1 < a.re) : IntegrableOn (P a) (Ioi 0) := by
  have := (veh a (s := 1) (by simp; linarith)).1
  unfold MellinConvergent at this
  refine this.congr_fun (λ t _ ↦ ?_) measurableSet_Ioi
  simp
lemma vib (a : ℂ) {s : ℂ} (ha : -1 < a.re) (hs : 0 < s.re + a.re) :
    HasMellin (λ t : ℝ ↦ (Real.log t : ℂ) * P a t) s (-1 / (s + a) ^ 2) := by
  have h7 : LocallyIntegrableOn (P a) (Ioi 0) := (viq a ha).locallyIntegrableOn
  have s2 : P a =O[atTop] (· ^ (-(s.re + 1))) := by
    refine EventuallyEq.trans_isBigO ?_ (Asymptotics.isBigO_zero _ _)
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [P, indicator_of_notMem (λ hm : t ∈ Ioc (0:ℝ) 1 ↦ absurd hm.2 (not_le.2 ht))]
  have a57 : P a =O[𝓝[>] 0] (· ^ (-(-a.re))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [P, Q3 (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.le⟩),
      Ze ht.1, neg_neg, one_mul,
      Real.norm_of_nonneg (Qm ht.1.le _)]
  obtain ⟨n3, fh⟩ := mellin_hasDerivAt_of_isBigO_rpow h7 s2 (by linarith) a57
    (by linarith)
  have f1 : s + a ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  have df : mellin (P a) =ᶠ[𝓝 s] λ z ↦ (z + a)⁻¹ := by
    have u7 : IsOpen {z : ℂ | 0 < z.re + a.re} :=
      isOpen_lt Qd (ZH.add Qd)
    filter_upwards [u7.mem_nhds hs] with z hz
    rw [(veh a hz).2, one_div]
  have h2 : HasDerivAt (λ z ↦ (z + a)⁻¹) (-1 / (s + a) ^ 2) s := by
    have := ((hasDerivAt_id s).add_const a).inv f1
    simp only [id] at this
    convert this using 1
    all_goals try with_reducible_and_instances rfl
  have h3 := (h2.congr_of_eventuallyEq df).unique fh
  refine ⟨?_, ?_⟩
  · refine (n3).congr_fun (λ t _ ↦ ?_) measurableSet_Ioi
    simp [ZC]
  · rw [h3]; unfold mellin; congr 1
noncomputable def prof (κ a₀ α β γ a b d : ℂ) : ℝ → ℂ :=
  indicator (Ioc 0 1) (λ t : ℝ ↦ κ * ((Real.log t : ℂ) * (t : ℂ) ^ a₀) +
    (α * (t : ℂ) ^ a + β * (t : ℂ) ^ b + γ * (t : ℂ) ^ d))
lemma vgg (κ a₀ α β γ a b d : ℂ) {s : ℂ} (nv : -1 < a₀.re) (fl : 0 < s.re + a₀.re)
    (ha : 0 < s.re + a.re) (hb : 0 < s.re + b.re) (hd : 0 < s.re + d.re) :
    HasMellin (prof κ a₀ α β γ a b d) s (κ * (-1 / (s + a₀) ^ 2) +
      (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d)))) := by
  have e : prof κ a₀ α β γ a b d = λ t ↦ κ • ((Real.log t : ℂ) * P a₀ t) +
      indicator (Ioc 0 1) (λ t : ℝ ↦ α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d) t := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1 <;> simp [prof, P, ht]
  rw [e]
  have h1 := vib a₀ nv fl
  have k1 := hasMellin_const_smul h1.1 κ
  have h2 := vhZ α β γ a b d ha hb hd
  have k := hasMellin_add k1.1 h2.1
  refine ⟨k.1, ?_⟩
  rw [k.2, k1.2, h1.2, h2.2, smul_eq_mul]
lemma vht (κ a₀ α β γ a b d : ℂ) {t : ℝ} (ht : 0 < t)
    (h1 : t = 1 → α + β + γ = 0) : ContinuousAt (prof κ a₀ α β γ a b d) t := by
  refine vfi ht ?_ (λ h ↦ by simp [h1 h])
  have hc : ∀ e : ℂ, ContinuousAt (λ u : ℝ ↦ (u : ℂ) ^ e) t :=
    λ e ↦ continuousAt_ofReal_cpow_const t e (Or.inr ht.ne')
  have hl : ContinuousAt (λ u : ℝ ↦ (Real.log u : ℂ)) t :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')
  exact (continuousAt_const.mul (hl.mul (hc a₀))).add
    (((continuousAt_const.mul (hc a)).add (continuousAt_const.mul (hc b))).add
      (continuousAt_const.mul (hc d)))
theorem vhA {y c : ℝ} (hy : 0 < y) (κ a₀ α β γ a b d : ℂ)
    (nv : -1 < a₀.re) (fl : 0 < c + a₀.re) (ha : 0 < c + a.re) (hb : 0 < c + b.re)
    (hd : 0 < c + d.re) (h1 : y⁻¹ = 1 → α + β + γ = 0) {F : ℂ → ℂ}
    (hF : ∀ t : ℝ, κ * (-1 / ((c : ℂ) + t * I + a₀) ^ 2) +
      (α * (1 / ((c : ℂ) + t * I + a)) + β * (1 / ((c : ℂ) + t * I + b)) +
        γ * (1 / ((c : ℂ) + t * I + d))) = F (c + t * I))
    (vj : Integrable λ t : ℝ ↦ F (c + t * I)) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) * F (c + t * I)
      = prof κ a₀ α β γ a b d y⁻¹ := by
  have f3 : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := by intro t; simp
  refine vhK hy ?_ ?_ vj (vht _ _ _ _ _ _ _ _ (Wf.2 hy) h1)
  · exact (vgg κ a₀ α β γ a b d (s := (c : ℂ)) nv (by simpa using fl)
      (by simpa using ha) (by simpa using hb) (by simpa using hd)).1
  · intro t
    rw [(vgg κ a₀ α β γ a b d (s := (c : ℂ) + t * I) nv (by rw [f3]; exact fl)
      (by rw [f3]; exact ha) (by rw [f3]; exact hb) (by rw [f3]; exact hd)).2, hF]
end Erdos985.Analytic.PerronAux
end
section
open Complex MeasureTheory Set Filter Topology
namespace Erdos985.Analytic.PerronAux
lemma vfH (c t : ℝ) : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, normSq_add_mul_I]
lemma vfG (c t : ℝ) : (c : ℂ) + t * I + 1 = ((c + 1 : ℝ) : ℂ) + t * I := by
  push_cast; ring
lemma vgU (c t : ℝ) : |t| ≤ ‖(c : ℂ) + t * I‖ := by
  simpa using Q0 ((c : ℂ) + t * I)
lemma vgn (c t : ℝ) (w : ℂ) : c - w.re ≤ ‖(c : ℂ) + t * I - w‖ := by
  have := Xd ((c : ℂ) + t * I - w)
  simpa using this
lemma vgf (c t : ℝ) (w : ℂ) : |t - w.im| ≤ ‖(c : ℂ) + t * I - w‖ := by
  have := Q0 ((c : ℂ) + t * I - w)
  simpa using this
lemma vis {c : ℝ} (_hc : 0 ≤ c) (t : ℝ) : c ≤ ‖(c : ℂ) + t * I‖ := by
  have := Xd ((c : ℂ) + t * I)
  simpa using this
lemma vgB {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ := by
  rw [vfG]
  have h1 := vfH c t
  have h2 := vfH (c + 1) t
  have := norm_nonneg ((c : ℂ) + t * I)
  have := norm_nonneg (((c + 1 : ℝ) : ℂ) + t * I)
  nlinarith
lemma vdG {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : 1 ≤ ‖(c : ℂ) + t * I + 1‖ := by
  rw [vfG]; have := vis (c := c + 1) (by linarith) t; linarith
lemma vfV (c t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ ^ 2 := by
  rw [vfH]
  have h1 : min (c ^ 2) 1 ≤ c ^ 2 := ZS _ _
  have h2 : min (c ^ 2) 1 ≤ 1 := ZJ _ _
  nlinarith [Qx t]
lemma veC {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h; have := congrArg re h; simp at this; linarith
lemma vbe {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I + 1 ≠ 0 := by
  intro h; have := congrArg re h; simp at this; linarith
lemma veo {c : ℝ} (t : ℝ) {w : ℂ} (hw : w.re < c) : (c : ℂ) + t * I - w ≠ 0 := by
  intro h; have := congrArg re h; simp at this; linarith
lemma vdY {c : ℝ} (hc : 0 < c) {G : ℝ → ℂ} (hG : Continuous G) {B : ℝ}
    (hB : ∀ t, ‖G t‖ ≤ B) :
    Integrable λ t : ℝ ↦ G t / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := XE (by positivity) ZV
  have vq : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine (integrable_inv_one_add_sq.const_mul (B / min (c ^ 2) 1)).mono' ?_ (Wn _ ?_)
  · refine (hG.div (by fun_prop) λ t ↦ ?_).aestronglyMeasurable
    exact QL (veC hc t) (vbe hc t)
  · intro t
    rw [norm_div, norm_mul]
    have hs := vfV c t
    have h1 := vgB hc.le t
    have a4 : 0 < ‖(c : ℂ) + t * I‖ := Qi.2 (veC hc t)
    have b69 : 0 < ‖(c : ℂ) + t * I + 1‖ := Qi.2 (vbe hc t)
    have key : min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc ‖G t‖ ≤ B := hB t
      _ = B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ * (min (c ^ 2) 1 * (1 + t ^ 2)) := by
          field_simp
      _ ≤ B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ *
          (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖) := by
          gcongr
lemma vce {c : ℝ} (hc : 0 < c) {G : ℝ → ℂ} (hG : Continuous G) {B : ℝ}
    (hB : ∀ t, ‖G t‖ ≤ B) {w : ℂ} (hw : w.re < c) :
    Integrable λ t : ℝ ↦
      G t / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hδ : 0 < c - w.re := by linarith
  have vq : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have vi : Continuous λ t : ℝ ↦ G t / ((c : ℂ) + t * I - w) :=
    hG.div (by fun_prop) λ t ↦ veo t hw
  have := vdY hc vi (B := B / (c - w.re)) λ t ↦ by
    rw [norm_div]
    exact div_le_div₀ vq (hB t) hδ (vgn c t w)
  refine this.congr (Wn _ λ t ↦ ?_)
  simp only
  rw [div_div, mul_assoc]
lemma veR {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    ‖(x : ℂ) ^ ((c : ℂ) + t * I)‖ = x ^ c := by
  rw [Ze hx]; simp
lemma vdi {x : ℝ} (hx : 0 < x) (c : ℝ) :
    Continuous λ t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 hx.ne'))
lemma vcm {x c : ℝ} (hx : 0 < x) (hc : 0 < c) {w : ℂ} (hw : w.re < c) :
    Integrable λ t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  vce hc (vdi hx c) (B := x ^ c)
    (λ t ↦ (veR hx c t).le) hw
lemma vdK {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Integrable λ t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  vdY hc (vdi hx c) (B := x ^ c)
    (λ t ↦ (veR hx c t).le)
lemma vgR {a b D θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (n8 : D ≤ a + b) (nh : 0 ≤ θ) (ng : θ ≤ 1) :
    1 / (a * b) ≤ (D / 2) ^ (-θ) * (a ^ (-(2 - θ)) + b ^ (-(2 - θ))) := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b → D ≤ a + b →
      1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := by
    intro a b ha hb a3 n8
    have hb2 : D / 2 ≤ b := by linarith
    have h1 : b ^ (-θ) ≤ (D / 2) ^ (-θ) :=
      QJ (by positivity) hb2 (by linarith)
    have hp : (0 : ℝ) ≤ 1 - θ := by linarith
    have di : a ^ (1 - θ) ≤ b ^ (1 - θ) := Q5 ha.le a3 hp
    have hA : a ^ (-(2 - θ)) = (a * a ^ (1 - θ))⁻¹ := by
      rw [Z0 ha.le, show 2 - θ = 1 + (1 - θ) by ring, Zf ha, ZF]
    have hB : b ^ (-θ) = b ^ (1 - θ) / b := by
      rw [Z0 hb.le, show θ = 1 - (1 - θ) by ring, Real.rpow_sub hb, ZF]
      field_simp
      rw [show 1 - (1 - (1 - θ)) = 1 - θ by ring]
    have b74 : 0 < a ^ (1 - θ) := Qv ha _
    have b73 : 0 < b ^ (1 - θ) := Qv hb _
    calc 1 / (a * b) ≤ b ^ (-θ) * a ^ (-(2 - θ)) := by
          rw [hA, hB, div_le_iff₀ (by positivity)]
          field_simp
          exact di
      _ ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := by
          gcongr
  have q5 : 0 ≤ a ^ (-(2 - θ)) := Qm ha.le _
  have vq : 0 ≤ b ^ (-(2 - θ)) := Qm hb.le _
  have dm : 0 ≤ (D / 2) ^ (-θ) := Qm (by positivity) _
  rcases Zn a b with h | h
  · calc 1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := key a b ha hb h n8
      _ ≤ _ := by gcongr; linarith
  · calc 1 / (a * b) = 1 / (b * a) := by rw [mul_comm]
      _ ≤ (D / 2) ^ (-θ) * b ^ (-(2 - θ)) := key b a hb ha h (by linarith)
      _ ≤ _ := by gcongr; linarith
lemma viP {c δ : ℝ} (t : ℝ) {w : ℂ} (hw : w.re ≤ c - δ) :
    min δ 1 / 2 * (1 + |t - w.im|) ≤ ‖(c : ℂ) + t * I - w‖ := by
  have h1 := vgn c t w
  have h2 := vgf c t w
  have h3 : min δ 1 ≤ δ := ZS _ _
  have h4 : min δ 1 ≤ 1 := ZJ _ _
  have h5 := Z6 (t - w.im)
  nlinarith
lemma vhO {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    1 / 2 * (1 + |t|) ≤ ‖(c : ℂ) + t * I + 1‖ := by
  have h1 := vdG hc t
  have h2 : |t| ≤ ‖(c : ℂ) + t * I + 1‖ := by
    rw [vfG]; exact vgU _ t
  linarith
lemma vbj {r : ℝ} (hr : 1 < r) (v : ℝ) :
    Integrable λ t : ℝ ↦ (1 + |t - v|) ^ (-r) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_right v
lemma vdz (r v : ℝ) :
    ∫ t : ℝ, (1 + |t - v|) ^ (-r) = ∫ t : ℝ, (1 + |t|) ^ (-r) :=
  integral_sub_right_eq_self (λ t : ℝ ↦ (1 + |t|) ^ (-r)) v
theorem veZ {δ θ : ℝ} (hδ : 0 < δ) (nh : 0 ≤ θ) (ng : θ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x c : ℝ, 0 < x → 0 < c → ∀ w : ℂ, w.re ≤ c - δ →
      Integrable (λ t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))) ∧
      ∫ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))‖
        ≤ K * x ^ c * (1 + ‖w‖) ^ (-θ) := by
  set r : ℝ := 2 - θ with gm
  have hr : 1 < r := by rw [gm]; linarith
  set m : ℝ := min δ 1 / 2 with su
  have hm : 0 < m := by rw [su]; exact half_pos (XE hδ ZV)
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-r) with hJ
  have hJ0 : 0 ≤ J := Z1 λ t ↦ Qm (by positivity) _
  set A : ℝ := m ^ (-r) + (1 / 2 : ℝ) ^ (-r) with hA
  have q5 : 0 ≤ A := by positivity
  refine ⟨(6⁻¹ : ℝ) ^ (-θ) * A * J, by positivity, ?_⟩
  intro x c hx hc w hw
  have zo : w.re < c := by linarith
  set D : ℝ := max 1 ‖w + 1‖ with b52
  have hD : 0 < D := Qf ZV (Qh _ _)
  set C : ℝ := x ^ c * (D / 2) ^ (-θ) with hC
  have vo : 0 ≤ C := by positivity
  set h : ℝ → ℝ := λ t ↦ C * (m ^ (-r) * (1 + |t - w.im|) ^ (-r) +
    (1 / 2 : ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r)) with hh
  have hint : Integrable h :=
    (((vbj hr w.im).const_mul _).add
      ((vbj hr 0).const_mul _)).const_mul _
  have da : ∀ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
      (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))‖ ≤ h t := by
    intro t
    set a := ‖(c : ℂ) + t * I - w‖
    set b := ‖(c : ℂ) + t * I + 1‖
    have ha : 0 < a := Qi.2 (veo t zo)
    have hb : 0 < b := Qi.2 (vbe hc t)
    have a72 : D ≤ a + b := by
      refine max_le (by have := vdG hc.le t; linarith) ?_
      have : w + 1 = ((c : ℂ) + t * I + 1) - ((c : ℂ) + t * I - w) := by ring
      rw [this]
      exact (ZA _ _).trans (by linarith)
    have n8 := vgR ha hb hD a72 nh ng.le
    have hal : a ^ (-r) ≤ m ^ (-r) * (1 + |t - w.im|) ^ (-r) := by
      rw [← QM hm.le (by positivity)]
      exact QJ (by positivity) (viP t hw) (by linarith)
    have hbl : b ^ (-r) ≤ (1 / 2 : ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r) := by
      rw [← QM (by norm_num) (by positivity), sub_zero]
      exact QJ (by positivity) (vhO hc.le t) (by linarith)
    rw [norm_div, veR hx, norm_mul, Xb]
    simp only [hh, hC]
    rw [mul_assoc]
    gcongr
    refine n8.trans ?_
    rw [gm] at hal hbl
    gcongr
  refine ⟨?_, ?_⟩
  · refine hint.mono' ?_ (Wn _ da)
    exact ((vdi hx c).div (by fun_prop) λ t ↦
      QL (veo t zo) (vbe hc t)).aestronglyMeasurable
  · calc _ ≤ ∫ t, h t := integral_mono_of_nonneg (Wn _ λ t ↦ norm_nonneg _) hint
          (Wn _ da)
      _ = C * A * J := by
          simp only [hh]
          rw [integral_const_mul, integral_add ((vbj hr w.im).const_mul _)
            ((vbj hr 0).const_mul _), integral_const_mul,
            integral_const_mul, vdz, vdz]
          rw [hA]; ring
      _ ≤ _ := by
          rw [hC]
          have i3 : (1 + ‖w‖) / 6 ≤ D / 2 := by
            have : ‖w‖ ≤ ‖w + 1‖ + 1 := by
              have := ZA (w + 1) 1; simpa using this
            have h1 : ‖w + 1‖ ≤ D := Qo _ _
            have h2 : (1 : ℝ) ≤ D := Qh _ _
            linarith
          have hθ' : (D / 2) ^ (-θ) ≤ (6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ) := by
            rw [← QM (by norm_num) (by positivity)]
            exact QJ (by positivity) (by linarith) (by linarith)
          calc x ^ c * (D / 2) ^ (-θ) * A * J
              ≤ x ^ c * ((6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ)) * A * J := by gcongr
            _ = _ := by ring
end Erdos985.Analytic.PerronAux
end
section
open Complex MeasureTheory Set
namespace Erdos985.Analytic
open PerronAux
theorem viI (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) :=
  PerronKernel.vfl y c hy hc
theorem veO (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w.re < c)
    (k4 : w ≠ 0) (i3 : w ≠ -1) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (x : ℂ) ^ w / (w * (w + 1)) - 1 / w + (x : ℂ) ^ (-1 : ℂ) / (1 + w) :=
  PerronKernel.vgY x c hx hc w hw k4 i3
theorem veJ (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w = 0) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (Real.log x : ℂ) - 1 + (x : ℂ) ^ (-1 : ℂ) := by
  subst hw
  have a1 : 0 < x := by linarith
  have key := vhA (c := c) a1 (-1) 0 (-1) 0 1 0 0 1
    (by simp) (by simpa using hc) (by simpa using hc)
    (by simpa using hc) (by simpa using (show 0 < c + 1 by linarith))
    (λ _ ↦ by ring) (F := λ s ↦ 1 / ((s - 0) * s * (s + 1)))
    (λ   t ↦  by
      have h0 := veC hc t
      have h1 := vbe hc t
      simp only [add_zero, sub_zero]
      field_simp
      ring)
    (vce hc (G := λ _ ↦ (1 : ℂ)) Qd (B := 1)
      (λ _ ↦ by simp) (w := 0) (by simpa using hc))
  simp only [mul_one_div] at key
  rw [key, prof, Q3 (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from
    ⟨Wf.2 a1, inv_le_one_of_one_le₀ hx⟩), cpow_neg_one, XH]
  push_cast
  simp only [cpow_one, cpow_zero]
  ring
theorem vga (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w = -1) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 1 - (x : ℂ) ^ (-1 : ℂ) - (x : ℂ) ^ (-1 : ℂ) * (Real.log x : ℂ) := by
  subst hw
  have a1 : 0 < x := by linarith
  have key := vhA (c := c) a1 1 1 1 (-1) 0 0 1 0
    (by simp) (by simpa using (show 0 < c + 1 by linarith)) (by simpa using hc)
    (by simpa using (show 0 < c + 1 by linarith)) (by simpa using hc)
    (λ _ ↦ by ring) (F := λ s ↦ 1 / ((s - -1) * s * (s + 1)))
    (λ   t ↦  by
      have h0 := veC hc t
      have h1 := vbe hc t
      simp only [add_zero, Xx]
      field_simp
      ring)
    (vce hc (G := λ _ ↦ (1 : ℂ)) Qd (B := 1)
      (λ _ ↦ by simp) (w := -1) (by simp; linarith))
  simp only [mul_one_div] at key
  rw [key, prof, Q3 (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from
    ⟨Wf.2 a1, inv_le_one_of_one_le₀ hx⟩), cpow_neg_one, XH]
  push_cast
  simp only [cpow_one, cpow_zero]
  ring
theorem vdy (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (w : ℂ) (hw : w.re < c) :
    Integrable λ t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  vcm hx hc hw
theorem vcQ {δ θ : ℝ} (hδ : 0 < δ) (nh : 0 ≤ θ) (ng : θ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x c : ℝ, 0 < x → 0 < c → ∀ w : ℂ, w.re ≤ c - δ →
      Integrable (λ t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))) ∧
      ∫ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))‖
        ≤ K * x ^ c * (1 + ‖w‖) ^ (-θ) :=
  veZ hδ nh ng
end Erdos985.Analytic
end
section
open Real Filter Topology
namespace Erdos985.Analytic.DigammaAux
lemma vhc {a : ℝ} (ha : 0 < a) :
    log (1 + a⁻¹) ≤ 1 / (2 * a) + 1 / (2 * (a + 1)) := by
  set y : ℝ := 1 / (2 * a + 1) with hy
  have r2 : 0 < y := by positivity
  have ni : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg : HasSum (λ k : ℕ ↦ 2 * y * (y ^ 2) ^ k) (2 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 * y)
  have a3 := hasSum_le (λ k : ℕ ↦ ?_) (hasSum_log_one_add_inv ha) hg
  · refine a3.trans (Q8 ?_)
    have h2a : (2 * a + 1) ≠ 0 := by positivity
    have e1 : 1 - y ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
      rw [hy]; field_simp; ring
    rw [e1, hy]
    field_simp
    ring
  · rw [← hy, pow_succ, ← Wc]
    have h1 : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [Zi (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    have h2 : 0 ≤ y ^ (2 * k) * y := by positivity
    nlinarith
end Erdos985.Analytic.DigammaAux
end
section
namespace Erdos985.Analytic
open Complex
end Erdos985.Analytic
end
section
open Real ArithmeticFunction
namespace Erdos985.Analytic.ConstantsAux
lemma vco (m : ℝ) (hm : 0 < m) :
    Real.log (m + 1) ≤ Real.log m + (1 / (2 * m) + 1 / (2 * (m + 1))) := by
  have h := Erdos985.Analytic.DigammaAux.vhc hm
  have e : Real.log (m + 1) = Real.log m + Real.log (1 + m⁻¹) := by
    rw [← Qu hm.ne' (by positivity)]
    congr 1
    field_simp
  linarith
lemma viH :
    Real.log 2 ≤ 0.6931471808 ∧ Real.log 3 ≤ 1.098749 ∧ Real.log 5 ≤ 1.609512 ∧
    Real.log 7 ≤ 1.945980 ∧ Real.log 11 ≤ 2.398001 ∧ Real.log 13 ≤ 2.565052 ∧
    Real.log 17 ≤ 2.833350 ∧ Real.log 19 ≤ 2.944613 := by
  have p2 := Zd.le
  have p3 : 2 * Real.log 3 ≤ 3 * Real.log 2 + (1 / (2 * 8) + 1 / (2 * (8 + 1))) := by
    have h := vco 8 (by norm_num)
    have e1 : Real.log (8 + 1) = 2 * Real.log 3 := by
      rw [show (8 : ℝ) + 1 = 3 ^ 2 by norm_num, Qn]; norm_num
    have e2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2^3 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p5 : 2 * Real.log 5 ≤ 3 * Real.log 2 + Real.log 3 + (1 / (2 * 24) + 1 / (2 * (24 + 1))) := by
    have h := vco 24 (by norm_num)
    have e1 : Real.log (24 + 1) = 2 * Real.log 5 := by
      rw [show (24 : ℝ) + 1 = 5 ^ 2 by norm_num, Qn]; norm_num
    have e2 : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
      rw [show (24 : ℝ) = 2^3 * 3 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p7 : 2 * Real.log 7 ≤ 4 * Real.log 2 + Real.log 3 + (1 / (2 * 48) + 1 / (2 * (48 + 1))) := by
    have h := vco 48 (by norm_num)
    have e1 : Real.log (48 + 1) = 2 * Real.log 7 := by
      rw [show (48 : ℝ) + 1 = 7 ^ 2 by norm_num, Qn]; norm_num
    have e2 : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
      rw [show (48 : ℝ) = 2^4 * 3 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p11 : 2 * Real.log 11 ≤ 3 * Real.log 2 + Real.log 3 + Real.log 5 + (1 / (2 * 120) + 1 / (2 * (120 + 1))) := by
    have h := vco 120 (by norm_num)
    have e1 : Real.log (120 + 1) = 2 * Real.log 11 := by
      rw [show (120 : ℝ) + 1 = 11 ^ 2 by norm_num, Qn]; norm_num
    have e2 : Real.log 120 = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (120 : ℝ) = 2^3 * 3 * 5 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p13 : 2 * Real.log 13 ≤ 3 * Real.log 2 + Real.log 3 + Real.log 7 + (1 / (2 * 168) + 1 / (2 * (168 + 1))) := by
    have h := vco 168 (by norm_num)
    have e1 : Real.log (168 + 1) = 2 * Real.log 13 := by
      rw [show (168 : ℝ) + 1 = 13 ^ 2 by norm_num, Qn]; norm_num
    have e2 : Real.log 168 = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by
      rw [show (168 : ℝ) = 2^3 * 3 * 7 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p17 : 2 * Real.log 17 ≤ 5 * Real.log 2 + 2 * Real.log 3 + (1 / (2 * 288) + 1 / (2 * (288 + 1))) := by
    have h := vco 288 (by norm_num)
    have e1 : Real.log (288 + 1) = 2 * Real.log 17 := by
      rw [show (288 : ℝ) + 1 = 17 ^ 2 by norm_num, Qn]; norm_num
    have e2 : Real.log 288 = 5 * Real.log 2 + 2 * Real.log 3 := by
      rw [show (288 : ℝ) = 2^5 * 3^2 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p19 : 2 * Real.log 19 ≤ 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + (1 / (2 * 360) + 1 / (2 * (360 + 1))) := by
    have h := vco 360 (by norm_num)
    have e1 : Real.log (360 + 1) = 2 * Real.log 19 := by
      rw [show (360 : ℝ) + 1 = 19 ^ 2 by norm_num, Qn]; norm_num
    have e2 : Real.log 360 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
      rw [show (360 : ℝ) = 2^3 * 3^2 * 5 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  norm_num at *
  refine ⟨p2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
end Erdos985.Analytic.ConstantsAux
end
section
open Complex ArithmeticFunction
namespace Erdos985.Analytic
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N : ℕ} [NeZero N]
noncomputable def vbK (χ : DirichletCharacter ℂ N) : ℕ := if χ.Even then 0 else 1
noncomputable def vaR (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  -(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * digamma ((s + vbK χ) / 2)
noncomputable def vbi (χ : DirichletCharacter ℂ N) (x : ℕ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
    (vaR χ (2 + t * I) - vaR χ 2) * (x : ℂ) ^ ((2 : ℂ) + t * I)
      / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))
noncomputable def vcY (x : ℕ) (ρ : ℂ) : ℂ :=
  (1 - 1 / (x : ℂ)) / (2 - ρ)
    - ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ + (x : ℂ) ^ (-1 : ℂ) / (1 + ρ))
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.StepAAux
open Complex
theorem vfz {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt Gamma (Gamma w * digamma w) w := by
  have hd : DifferentiableAt ℂ Gamma w := differentiableAt_Gamma w λ m h ↦ by
    rw [h] at hw; simp at hw; linarith [(Qj m : (0 : ℝ) ≤ m)]
  convert hd.hasDerivAt using 1
  all_goals try with_reducible_and_instances rfl
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero_of_re_pos hw)]
theorem hasDerivAt_Gammaℝ {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt Gammaℝ (Gammaℝ w * (-(1 / 2) * (Real.log Real.pi : ℂ)
      + (1 / 2) * digamma (w / 2))) w := by
  have h1 : HasDerivAt (λ z : ℂ ↦ -z / 2) (-1 / 2) w := by
    simpa using ((hasDerivAt_id w).neg.div_const 2)
  have h2 := h1.const_cpow (c := (Real.pi : ℂ)) (Or.inl (by exact_mod_cast Xl))
  have h3 : HasDerivAt (λ z : ℂ ↦ z / 2) (1 / 2) w := by
    simpa using (hasDerivAt_id w).div_const 2
  have rj : 0 < (w / 2).re := by simp; linarith
  have h4 := (vfz rj).comp w h3
  have h5 := h2.mul h4
  have b2 : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (ofReal_log Zp.le).symm
  convert h5 using 1
  all_goals try with_reducible_and_instances rfl
  · rfl
  · rw [b2, Gammaℝ_def]; simp only [Function.comp_apply]; ring
variable {N : ℕ}
end Erdos985.Analytic.StepAAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.XiOrderAux
open Real
def vaq (F : ℂ → ℂ) : Prop :=
  ∃ K a b : ℝ, 0 ≤ a ∧ 3 ≤ b ∧ ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))
lemma vcD {u : ℝ} (hu : 3 ≤ u) : 1 ≤ log u := by
  have h3 : exp 1 < 3 := Qf exp_one_lt_d9 (by norm_num)
  rw [le_log_iff_exp_le (by linarith)]
  linarith
lemma vhN {u v : ℝ} (hu : 1 ≤ u) (nl : u ≤ v) : u * log u ≤ v * log v :=
  Qw nl (Ql (by linarith) nl) (Qs hu) (by linarith)
lemma viu {a a' b b' y y' : ℝ} (ha : 0 ≤ a) (nw : a ≤ a') (hb : 3 ≤ b) (hy : 0 ≤ y)
    (a3 : y + b ≤ y' + b') :
    a * ((y + b) * log (y + b)) ≤ a' * ((y' + b') * log (y' + b')) := by
  have h1 : 1 ≤ log (y + b) := vcD (by linarith)
  have h2 : (y + b) * log (y + b) ≤ (y' + b') * log (y' + b') :=
    vhN (by linarith) a3
  have h3 : 0 ≤ (y' + b') * log (y' + b') := by nlinarith
  exact Qw nw h2 (by nlinarith) (ha.trans nw)
lemma vaq.vgA {F : ℂ → ℂ} {K a b : ℝ}
    (h : ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (QE _)
lemma vaq.mono {F : ℂ → ℂ} {K a b : ℝ} (ha : 0 ≤ a) (hb : 3 ≤ b)
    (h : ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))) {a' b' : ℝ} (nw : a ≤ a')
    (nu : b ≤ b') : ∀ s, ‖F s‖ ≤ K * exp (a' * ((‖s‖ + b') * log (‖s‖ + b'))) := by
  intro s
  refine (h s).trans (Qa ?_ (vaq.vgA h))
  exact Qq.2 (viu ha nw hb (norm_nonneg _) (by linarith))
lemma vaq.congr {F G : ℂ → ℂ} (hF : vaq F) (h : ∀ s, F s = G s) : vaq G := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  exact ⟨K, a, b, ha, hb, λ s ↦ h s ▸ hK s⟩
lemma vaq.const (c : ℂ) : vaq (λ _ ↦ c) :=
  ⟨‖c‖, 0, 3, le_rfl, le_rfl, λ s ↦ by simp⟩
lemma vaq.add {F G : ℂ → ℂ} (hF : vaq F) (hG : vaq G) :
    vaq (λ s ↦ F s + G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', bq, bp, ny⟩ := hG
  refine ⟨K + K', max a a', max b b', QV ha, QV hb, λ s ↦ ?_⟩
  have h1 := vaq.mono ha hb hK (Qh a a') (Qh b b') s
  have h2 := vaq.mono bq bp ny (Qo a a') (Qo b b') s
  calc ‖F s + G s‖ ≤ ‖F s‖ + ‖G s‖ := Xq _ _
    _ ≤ _ := by rw [add_mul]; exact QC h1 h2
lemma vaq.mul {F G : ℂ → ℂ} (hF : vaq F) (hG : vaq G) :
    vaq (λ s ↦ F s * G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', bq, bp, ny⟩ := hG
  refine ⟨K * K', a + a', max b b', add_nonneg ha bq, QV hb, λ s ↦ ?_⟩
  have h1 := vaq.mono ha hb hK le_rfl (Qh b b') s
  have h2 := vaq.mono bq bp ny le_rfl (Qo b b') s
  rw [norm_mul]
  calc ‖F s‖ * ‖G s‖ ≤ _ := Qw h1 h2 (norm_nonneg _)
        (Qk (vaq.vgA hK) (QE _).le)
    _ = _ := by rw [add_mul a a', exp_add]; ring
lemma vaq.comp {F : ℂ → ℂ} (hF : vaq F) {g : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hg : ∀ s, ‖g s‖ ≤ ‖s‖ + d) : vaq (λ s ↦ F (g s)) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  refine ⟨K, a, b + d, ha, by linarith, λ s ↦ (hK (g s)).trans ?_⟩
  refine Qa (Qq.2 ?_) (vaq.vgA hK)
  exact viu ha le_rfl hb (norm_nonneg _) (by linarith [hg s])
end Erdos985.Analytic.XiOrderAux
end
section
namespace Erdos985.Analytic.XiOrderAux
open Real Set MeasureTheory
open scoped Nat
lemma vdL {y : ℝ} (hy : 0 < y) (m : ℕ) : exp (-y) ≤ m ! * y⁻¹ ^ m := by
  have h := X6 (x := y) (hx := hy.le) (n := m)
  have a4 : 0 < y ^ m / m ! := by positivity
  rw [exp_neg]
  calc (exp y)⁻¹ ≤ (y ^ m / m !)⁻¹ := inv_anti₀ a4 h
    _ = m ! * y⁻¹ ^ m := by rw [inv_div, inv_pow, div_eq_mul_inv]
noncomputable def vei : ℝ → ℝ :=
  (Ioc 0 1).indicator (λ _ ↦ (1 : ℝ)) + (Ioi 1).indicator (λ t ↦ t ^ (-2 : ℝ))
lemma vgO : IntegrableOn vei (Ioi 0) := by
  have h1 : Integrable ((Ioc (0 : ℝ) 1).indicator (λ _ ↦ (1 : ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have h2 : Integrable ((Ioi (1 : ℝ)).indicator (λ t : ℝ ↦ t ^ (-2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  exact (h1.add h2).integrableOn
lemma via (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * vei t := by
  have an : |s.re| ≤ ‖s‖ := Zz s
  have hk := P.hk
  have hA : 0 ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by positivity
  rw [norm_smul, Ze ht, Complex.sub_re, Complex.one_re]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  ·
    have s9 : vei t = 1 := by
      simp [vei, indicator, ht, h1.le, not_lt.2 h1.le]
    rw [s9, mul_one]
    have tn : P.f_modif t = (P.ε * ((1 / t) ^ P.k : ℝ)) • (P.g (1 / t) - P.g₀) := by
      have zw := P.h_feq (1 / t) (by simpa using ht)
      rw [one_div_one_div] at zw
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator, mem_Ioi, mem_Ioo, ht, h1,
        and_self, ite_true, not_lt.2 h1.le, ite_false, zero_add, zw, smul_sub]
      congr 2
      rw [one_div, inv_rpow ht.le, Z0 ht.le]
    have h1t : 1 < 1 / t := by rw [lt_one_div ZV ht, div_one]; exact h1
    rw [tn, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Q4 (by positivity)]
    have zv := hg (1 / t) h1t
    have he := vdL (show 0 < p * (1 / t) by positivity) m
    rw [Wd] at zv
    have yx : t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m) ≤ 1 := by
      rw [one_div, inv_inv, inv_rpow ht.le, ← Z0 ht.le, ← rpow_natCast,
        ← Zf ht, ← Zf ht]
      apply rpow_le_one ht.le h1.le
      have := neg_abs_le s.re
      linarith
    calc t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * ‖P.g (1 / t) - P.g₀‖)
        ≤ t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * (C * (m ! * (p * (1 / t))⁻¹ ^ m))) := by
          gcongr
          exact zv.trans (Qa he hC)
      _ = C * ‖P.ε‖ * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m)) := by
          rw [We, mul_pow]; ring
      _ ≤ C * ‖P.ε‖ * m ! * p⁻¹ ^ m * 1 := by gcongr
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by
          rw [mul_one]; gcongr; exact Qo _ _
  · have h0 : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
    rw [h0, norm_zero, mul_zero]
    exact Qk hA (by simp [vei])
  ·
    have s9 : vei t = t ^ (-2 : ℝ) := by
      simp [vei, indicator, h1, not_le.2 h1]
    rw [s9]
    have tn : P.f_modif t = P.f t - P.f₀ := by
      simp [WeakFEPair.f_modif, indicator, h1, not_lt.2 h1.le]
    rw [tn]
    have he := vdL (show 0 < p * t by positivity) m
    have zx := hf t h1
    rw [Wd] at zx
    have i4 : 0 < t := ht
    have yx : t ^ (s.re - 1) * t⁻¹ ^ m ≤ t ^ (-2 : ℝ) := by
      rw [inv_pow, ← rpow_natCast, ← Z0 ht.le, ← Zf ht]
      apply Za h1.le
      have := le_abs_self s.re
      linarith
    calc t ^ (s.re - 1) * ‖P.f t - P.f₀‖
        ≤ t ^ (s.re - 1) * (C * (m ! * (p * t)⁻¹ ^ m)) := by
          gcongr
          exact zx.trans (Qa he hC)
      _ = C * 1 * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * t⁻¹ ^ m) := by
          rw [We, mul_pow]; ring
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * t ^ (-2 : ℝ) := by
          gcongr
          exact Qh _ _
lemma viS (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) :
    ‖P.Λ₀ s‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * ∫ t in Ioi 0, vei t := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (vgO.const_mul _) ?_
  exact X5 measurableSet_Ioi
    (λ t ht ↦ via P hp hC hf hg s m hm t ht)
theorem vhW (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t)) : vaq P.Λ₀ := by
  set I0 := ∫ t in Ioi 0, vei t
  set Q := max 1 p⁻¹
  have hQ : 1 ≤ Q := Qh _ _
  have hk := P.hk
  set b := P.k + 5
  refine ⟨C * max 1 ‖P.ε‖ * I0, 1 + log Q, b, by linarith [Qs hQ], by linarith,
    λ s ↦ ?_⟩
  set m := ⌈‖s‖ + P.k + 1⌉₊
  have hm : ‖s‖ + P.k + 1 ≤ m := Nat.le_ceil _
  have bf : (m : ℝ) ≤ ‖s‖ + b := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ‖s‖ + P.k + 1 by positivity)
    linarith
  have be : (1 : ℝ) ≤ m := by linarith [norm_nonneg s]
  have hI0 : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi (λ t _ ↦ by
    simp only [vei, Pi.add_apply]
    exact add_nonneg (indicator_nonneg (λ _ _ ↦ zero_le_one) _)
      (indicator_nonneg (λ t ht ↦ Qm (Qg (Xz zero_lt_one ht)) _) _))
  refine (viS P hp hC hf hg s m hm).trans ?_
  have f2   : (m ! : ℝ) * p⁻¹ ^ m ≤ exp ((1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b))) := by
    have h1 : (m ! : ℝ) * p⁻¹ ^ m ≤ ((m : ℝ) * Q) ^ m := by
      rw [mul_pow]
      gcongr
      · exact_mod_cast Nat.factorial_le_pow m
      · exact Qo _ _
    have h2 : ((m : ℝ) * Q) ^ m = exp (m * log (m * Q)) := by
      rw [← Qn, exp_log (by positivity)]
    have hL : 1 ≤ log (‖s‖ + b) := vcD (by linarith [norm_nonneg s])
    have xs : 0 ≤ log Q := Qs hQ
    have h3 : (m : ℝ) * log (m * Q) ≤ (1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b)) := by
      rw [log_mul (by positivity) (by positivity)]
      have e1 : (m : ℝ) * log m ≤ (‖s‖ + b) * log (‖s‖ + b) := vhN be bf
      have e2 : (m : ℝ) * log Q ≤ (‖s‖ + b) * log (‖s‖ + b) * log Q := by
        have : (m : ℝ) ≤ (‖s‖ + b) * log (‖s‖ + b) := by nlinarith
        exact Qb this xs
      nlinarith
    rw [h2] at h1
    exact h1.trans (Qq.2 h3)
  have hE : 0 ≤ C * max 1 ‖P.ε‖ := by positivity
  calc C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * I0 = C * max 1 ‖P.ε‖ * I0 * (m ! * p⁻¹ ^ m) := by ring
    _ ≤ _ := by gcongr
end Erdos985.Analytic.XiOrderAux
end
section
namespace Erdos985.Analytic.XiOrderAux
open Real Set Filter Asymptotics HurwitzZeta
lemma veK {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) {p : ℝ} (hp : 0 ≤ p)
    (h : F =O[atTop] λ x ↦ exp (-p * x)) :
    ∃ C, 0 ≤ C ∧ ∀ t, 1 < t → |F t| ≤ C * exp (-p * t) := by
  obtain ⟨c, uh⟩ := h.bound
  obtain ⟨T, hT⟩ := eventually_atTop.1 uh
  set T' := max T 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T')).exists_bound_of_continuousOn
    (hc.mono (λ x hx ↦ Qf zero_lt_one hx.1))
  refine ⟨max (max c 0) (max M 0 * exp (p * T')), by positivity, λ t ht ↦ ?_⟩
  rcases Zn T' t with h1 | h1
  · have := hT t ((Qh _ _).trans h1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Zj (QE _)] at this
    refine this.trans (Qb ?_ (QE _).le)
    exact (Qh _ _).trans (Qh _ _)
  · have h2 := hM t ⟨ht.le, h1⟩
    rw [Real.norm_eq_abs] at h2
    calc |F t| ≤ max M 0 := h2.trans (Qh _ _)
      _ ≤ max M 0 * (exp (p * T') * exp (-p * t)) := by
          refine ZL (Qo _ _) ?_
          rw [← exp_add, one_le_exp_iff]
          nlinarith
      _ = (max M 0 * exp (p * T')) * exp (-p * t) := by ring
      _ ≤ _ := Qb (Qo _ _) (QE _).le
lemma vir {f g : ℝ → ℝ} {p₁ p₂ C₁ C₂ : ℝ} (nr : 0 < p₁) (nq : 0 < p₂)
    (jf : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hf : ∀ t, 1 < t → f t ≤ C₁ * exp (-p₁ * t)) (hg : ∀ t, 1 < t → g t ≤ C₂ * exp (-p₂ * t)) :
    ∃ p C, 0 < p ∧ 0 ≤ C ∧ (∀ t, 1 < t → f t ≤ C * exp (-p * t)) ∧
      (∀ t, 1 < t → g t ≤ C * exp (-p * t)) := by
  refine ⟨min p₁ p₂, max C₁ C₂, XE nr nq, QV jf, λ t ht ↦ ?_,
    λ t ht ↦ ?_⟩
  · refine (hf t ht).trans (Qw (Qh _ _) (Qq.2 ?_) (QE _).le
      (QV jf))
    nlinarith [ZS p₁ p₂]
  · refine (hg t ht).trans (Qw (Qo _ _) (Qq.2 ?_) (QE _).le
      (QV jf))
    nlinarith [ZJ p₁ p₂]
lemma vif (a : UnitAddCircle) : vaq (hurwitzEvenFEPair a).Λ₀ := by
  obtain ⟨p₁, nr, h₁⟩ := isBigO_atTop_evenKernel_sub a
  obtain ⟨p₂, nq, h₂⟩ := isBigO_atTop_cosKernel_sub a
  obtain ⟨C₁, jf, uj⟩ := veK
    ((continuousOn_evenKernel a).sub continuousOn_const) nr.le h₁
  obtain ⟨C₂, hC₂, ui⟩ := veK
    ((continuousOn_cosKernel a).sub continuousOn_const) nq.le h₂
  obtain ⟨p, C, hp, hC, hf, hg⟩ := vir nr nq jf hC₂ uj ui
  refine vhW _ hp hC (λ t ht ↦ ?_) (λ t ht ↦ ?_)
  · have : (hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀ =
        ((evenKernel a t - if a = 0 then 1 else 0 : ℝ) : ℂ) := by
      simp only [hurwitzEvenFEPair, Function.comp_apply]
      split_ifs <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hf t ht
  · have : (hurwitzEvenFEPair a).g t - (hurwitzEvenFEPair a).g₀ =
        ((cosKernel a t - 1 : ℝ) : ℂ) := by
      simp [hurwitzEvenFEPair]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hg t ht
lemma vdA (a : UnitAddCircle) :
    vaq (completedHurwitzZetaEven₀ a) := by
  refine (((vif a).comp (g := λ s ↦ s / 2) le_rfl (λ s ↦ ?_)).mul
    (vaq.const (1 / 2))).congr (λ s ↦ ?_)
  · rw [norm_div, Complex.norm_two, add_zero]
    linarith [norm_nonneg s]
  · simp only [completedHurwitzZetaEven₀]; ring
end Erdos985.Analytic.XiOrderAux
end
section
open Complex
namespace Erdos985.Analytic
noncomputable def van (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1
theorem vbs : Differentiable ℂ van := by
  unfold van
  have := differentiable_completedZeta₀
  fun_prop
theorem vgV {s : ℂ} (r3 : s ≠ 0) (u5 : s ≠ 1) :
    van s = s * (s - 1) * completedRiemannZeta s := by
  have h1 : (1 : ℂ) - s ≠ 0 := Qz.mpr (Ne.symm u5)
  have h2 : s - 1 ≠ 0 := Qz.mpr u5
  rw [van, completedRiemannZeta_eq]
  field_simp
  ring
theorem vcj : van 0 = 1 := by simp [van]
open XiOrderAux in
theorem vgS {F : ℂ → ℂ} (hF : vaq F) :
    ∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)) := by
  obtain ⟨K, a, b, ha, hb, h⟩ := hF
  have hK : 0 ≤ K := vaq.vgA h
  set lb := Real.log b
  have hlb : 0 ≤ lb := Qs (by linarith)
  set C₀ := a * (2 * lb + 1 + 2 * b)
  set D := a * (b * (lb + 1))
  refine ⟨max (K * Real.exp D) C₀, λ s ↦ (h s).trans ?_⟩
  set u := ‖s‖
  have hu : 0 ≤ u := norm_nonneg s
  set ℓ := Real.log (u + 2)
  have hℓ2 : (1 / 2 : ℝ) ≤ ℓ := by
    have := Z7
    have : Real.log 2 ≤ ℓ := Ql (by norm_num) (by linarith)
    linarith
  have hℓu : ℓ ≤ u + 1 := by
    have := Q7 (show 0 < u + 2 by linarith); linarith
  have hL : 0 ≤ u * ℓ := by positivity
  have h1 : Real.log (u + b) ≤ lb + ℓ := by
    rw [← Qu (by linarith) (by linarith)]
    exact Ql (by linarith) (by nlinarith)
  have h2 : u ≤ 2 * (u * ℓ) := by nlinarith
  have key : a * ((u + b) * Real.log (u + b)) ≤ C₀ * (u * ℓ) + D := by
    have e : (u + b) * Real.log (u + b) ≤ (2 * lb + 1 + 2 * b) * (u * ℓ) + b * (lb + 1) := by
      calc (u + b) * Real.log (u + b) ≤ (u + b) * (lb + ℓ) :=
            Qa h1 (by linarith)
        _ = lb * u + u * ℓ + b * lb + b * ℓ := by ring
        _ ≤ lb * (2 * (u * ℓ)) + u * ℓ + b * lb + b * (2 * (u * ℓ) + 1) := by
            gcongr; linarith
        _ = _ := by ring
    have := Qa e ha
    simp only [C₀, D]; nlinarith
  calc K * Real.exp (a * ((u + b) * Real.log (u + b)))
      ≤ K * Real.exp (C₀ * (u * ℓ) + D) := by gcongr
    _ = K * Real.exp D * Real.exp (C₀ * (u * ℓ)) := by
        rw [Real.exp_add]; ring
    _ ≤ max (K * Real.exp D) C₀ * Real.exp (max (K * Real.exp D) C₀ * (u * ℓ)) :=
        Qw         (Qh          _ _)
          (Qq.mpr (Qb (Qo _ _) hL))
          (QE _).le (QV (by positivity))
    _ = _ := by ring_nf
theorem vek :
    ∃ C : ℝ, ∀ s : ℂ, ‖van s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)) := by
  open XiOrderAux in
  have zu : vaq (λ s : ℂ ↦ s) := by
    refine ⟨1, 1, 3, zero_le_one, le_rfl, λ s ↦ ?_⟩
    have h3 : 1 ≤ Real.log (‖s‖ + 3) := vcD (by linarith [norm_nonneg s])
    have := QN ‖s‖
    have : ‖s‖ ≤ (‖s‖ + 3) * Real.log (‖s‖ + 3) := by nlinarith [norm_nonneg s]
    have : Real.exp ‖s‖ ≤ Real.exp (1 * ((‖s‖ + 3) * Real.log (‖s‖ + 3))) :=
      Qq.mpr (by linarith)
    linarith
  open XiOrderAux in
  have h : vaq van :=
    (((zu.mul  (zu.add  (vaq.const (-1)))).mul
      (vdA 0)).add (vaq.const 1)).congr λ s ↦ by
        simp only [van, completedRiemannZeta₀]; ring
  exact vgS h
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.IdentityAux
open Complex MeasureTheory
theorem vgD {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f) (q2 : ∀ i, Integrable (F i))
    (v8 : Summable λ i ↦ ∫ t, ‖F i t‖) (c3 : ∀ t, HasSum (λ i ↦ F i t) (f t)) :
    Integrable f := by
  refine ⟨hf, ?_⟩
  have h1 : ∀ t, ‖f t‖ₑ ≤ ∑' i, ‖F i t‖ₑ := λ t ↦ by
    rw [← (c3 t).tsum_eq]; exact enorm_tsum_le_tsum_enorm
  unfold HasFiniteIntegral
  calc ∫⁻ t, ‖f t‖ₑ ≤ ∫⁻ t, ∑' i, ‖F i t‖ₑ := lintegral_mono h1
    _ = ∑' i, ∫⁻ t, ‖F i t‖ₑ := lintegral_tsum λ i ↦ (q2 i).1.enorm
    _ = ∑' i, ENNReal.ofReal (∫ t, ‖F i t‖) := by
        congr 1; funext i; rw [ofReal_integral_norm_eq_lintegral_enorm (q2 i)]
    _ = ENNReal.ofReal (∑' i, ∫ t, ‖F i t‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (λ i ↦ Z1 λ _ ↦ norm_nonneg _)
          v8).symm
    _ < ⊤ := ENNReal.ofReal_lt_top
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic.IdentityAux
end
section
namespace Erdos985.Analytic.IdentityAux
open Complex MeasureTheory
noncomputable def kern (x t : ℝ) : ℂ :=
  (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))
noncomputable def vcy (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))
noncomputable def vbC (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (1 / ((2 : ℂ) + t * I - ρ) - 1 / (2 - ρ)) * kern x t
lemma vgM (t : ℝ) : (2 : ℂ) + t * I ≠ 0 := λ h ↦ by
  have := congrArg re h; simp at this
lemma ves (t : ℝ) : (2 : ℂ) + t * I + 1 ≠ 0 := λ h ↦ by
  have := congrArg re h; simp at this; norm_num at this
lemma vfj {ρ : ℂ} (hρ : ρ.re < 2) (t : ℝ) : (2 : ℂ) + t * I - ρ ≠ 0 := λ h ↦ by
  have := congrArg re h; simp at this; linarith
lemma vhD {ρ : ℂ} (hρ : ρ.re < 2) : (2 : ℂ) - ρ ≠ 0 := λ h ↦ by
  have := congrArg re h; simp at this; linarith
lemma vhv (x : ℝ) (ρ : ℂ) (t : ℝ) :
    vbC x ρ t = vcy x ρ t - (1 / (2 - ρ)) * kern x t := by
  unfold vbC vcy kern
  simp only [div_eq_mul_inv, We]
  ring
lemma vbQ {x : ℝ} (hx : 0 < x) : Integrable (kern x) := by
  have := PerronKernel.vhj 2 x QZ hx
  unfold PerronKernel.K at this
  simp only [ofReal_ofNat] at this
  exact this
lemma vdI {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (vcy x ρ) := by
  have := vdy x 2 hx QZ ρ (by simpa using hρ)
  simp only [ofReal_ofNat] at this
  exact this
lemma veL {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (vbC x ρ) := by
  have : vbC x ρ = λ t ↦ vcy x ρ t - (1 / (2 - ρ)) * kern x t :=
    funext (vhv x ρ)
  rw [this]
  exact (vdI hx hρ).sub ((vbQ hx).const_mul _)
lemma vgI {x : ℝ} (hx : 1 ≤ x) :
    ∫ t, kern x t = 2 * Real.pi * (1 - 1 / (x : ℂ)) := by
  have h := PerronKernel.vgL x 2 (by linarith) QZ
  simp only [ofReal_ofNat] at h
  rw [show (∫ t, kern x t) = _ from h, ite_eq_left_iff.2 (λ h ↦ absurd hx h)]
  push_cast
  ring
lemma vho (x : ℕ) (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re < 2) (j8 : ρ ≠ 0)
    (cv : ρ ≠ -1) :
    ∫ t, vbC (x : ℝ) ρ t = -(2 * Real.pi) * vcY x ρ := by
  have nk : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have a1 : (0 : ℝ) < x := by linarith
  have h := veO (x : ℝ) 2 nk QZ ρ (by simpa using hρ) j8 cv
  simp only [ofReal_ofNat, ofReal_natCast] at h
  have r4 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    QL Xp (ofReal_ne_zero.2 Zp.ne')
  have hR : ∫ t, vcy (x : ℝ) ρ t = 2 * Real.pi * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ
      + (x : ℂ) ^ (-1 : ℂ) / (1 + ρ)) := by
    rw [← h, ← mul_assoc, Z5 r4, one_mul]
    simp [vcy]
  have hK := vgI nk
  simp_rw [vhv]
  rw [Wb (vdI a1 hρ) ((vbQ a1).const_mul _),
    integral_const_mul, hR, hK]
  simp only [ofReal_natCast]
  unfold vcY
  ring
lemma vhI {x : ℝ} {ρ : ℂ} (hρ : ρ.re < 2) (t : ℝ) :
    ‖vbC x ρ t‖ ≤
      ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1))‖
        / ‖(2 : ℂ) - ρ‖ := by
  have h0 := vgM t
  have h1 := ves t
  have h2 := vfj hρ t
  have h3 := vhD hρ
  have k6  : vbC x ρ t = ((2 - ((2 : ℂ) + t * I)) / ((2 : ℂ) + t * I)) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1)))
        / (2 - ρ) := by
    unfold vbC kern
    field_simp
    ring
  rw [k6, norm_div, norm_mul]
  gcongr
  calc ‖(2 - ((2 : ℂ) + t * I)) / ((2 : ℂ) + t * I)‖ * _ ≤ 1 * _ := by
        gcongr
        rw [norm_div, Zi (Qi.2 h0)]
        have e : (2 : ℂ) - ((2 : ℂ) + t * I) = -(t * I) := by ring
        rw [e, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
        have := Q0 ((2 : ℂ) + t * I)
        simpa using this
    _ = _ := one_mul _
theorem vfu :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ ρ : ℂ, ρ.re < 1 → ρ ≠ 0 →
      ∫ t, ‖vbC x ρ t‖ ≤ C * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := vcQ (δ := 1) (θ := 1 / 2) ZV
    (by norm_num) (by norm_num)
  refine ⟨3 * K, by positivity, λ x hx ρ hρ j8 ↦ ?_⟩
  obtain ⟨hint, ul⟩ := hK x 2 hx QZ ρ (by norm_num; exact hρ.le)
  simp only [ofReal_ofNat] at hint ul
  have zn : ρ.re < 2 := by linarith
  have ha : 1 < ‖(2 : ℂ) - ρ‖ := by
    have := Xd ((2 : ℂ) - ρ); simp at this; linarith
  have hr : 0 < ‖ρ‖ := Qi.2 j8
  calc ∫ t, ‖vbC x ρ t‖
      ≤ ∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1))‖
          / ‖(2 : ℂ) - ρ‖ :=
        integral_mono (veL hx zn).norm (hint.norm.div_const _)
          (vhI zn)
    _ = (∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1))‖)
          / ‖(2 : ℂ) - ρ‖ := integral_div _ _
    _ ≤ K * x ^ (2 : ℝ) * (1 + ‖ρ‖) ^ (-(1 / 2 : ℝ)) / ‖(2 : ℂ) - ρ‖ := by gcongr
    _ ≤ 3 * K * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ) := by
        have a3 : ‖ρ‖ ≤ 3 * ‖(2 : ℂ) - ρ‖ := by
          have := ZA (2 : ℂ) ((2 : ℂ) - ρ)
          simp at this
          linarith
        have cx : ‖ρ‖ ^ (1 / 2 : ℝ) ≤ (1 + ‖ρ‖) ^ (1 / 2 : ℝ) :=
          Q5 hr.le (by linarith) (by norm_num)
        rw [Z0 (by positivity), Zf hr, ZF]
        have hp1 : 0 < (1 + ‖ρ‖) ^ (1 / 2 : ℝ) := by positivity
        have hp2 : 0 < ‖ρ‖ ^ (1 / 2 : ℝ) := by positivity
        have hxk : 0 ≤ K * x ^ (2 : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc K * x ^ (2 : ℝ) * ((1 + ‖ρ‖) ^ (1 / 2 : ℝ))⁻¹ * (‖ρ‖ * ‖ρ‖ ^ (1 / 2 : ℝ))
            ≤ K * x ^ (2 : ℝ) * ((1 + ‖ρ‖) ^ (1 / 2 : ℝ))⁻¹
                * (3 * ‖(2 : ℂ) - ρ‖ * (1 + ‖ρ‖) ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = 3 * K * x ^ (2 : ℝ) * ‖(2 : ℂ) - ρ‖ := by
              field_simp
end Erdos985.Analytic.IdentityAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory IdentityAux
open scoped Classical
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.BoundsAux
open Complex
lemma viR (x : ℕ) (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    vcY x ρ = 2 / (ρ * (2 - ρ)) - (3 / (x : ℂ)) / ((2 - ρ) * (1 + ρ))
      - (x : ℂ) ^ ρ / (ρ * (ρ + 1)) := by
  have h0 : ρ ≠ 0 := λ h ↦ by rw [h] at hρ; norm_num at hρ
  have h2 : (2 : ℂ) - ρ ≠ 0 := λ h ↦ by
    have := congrArg Complex.re h; simp [hρ] at this; norm_num at this
  have h1 : (1 : ℂ) + ρ ≠ 0 := λ h ↦ by
    have := congrArg Complex.re h; simp [hρ] at this; norm_num at this
  have vu : ρ + 1 ≠ 0 := by rwa [add_comm]
  have a1 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  unfold vcY
  rw [cpow_neg_one]
  field_simp
  ring
lemma vic {ρ : ℂ} (hρ : ρ.re = 1 / 2) : ‖(2 : ℂ) - ρ‖ = ‖ρ + 1‖ := by
  rw [← Complex.norm_conj (ρ + 1)]
  congr 1
  apply Complex.ext <;> norm_num [hρ]
lemma vch {ρ : ℂ} (hρ : ρ.re = 1 / 2) : ‖ρ‖ ≤ ‖ρ + 1‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp [Complex.normSq_apply, hρ]
  norm_num
end Erdos985.Analytic.BoundsAux
namespace Erdos985.Analytic
open Complex BoundsAux
end Erdos985.Analytic
end
section
open Real ArithmeticFunction
namespace Erdos985.Analytic.BoundsAux
lemma viM (f : ℕ → ℝ) (n : ℕ) :
    LSeries.term (λ n ↦ (f n : ℂ)) 2 n = ((f n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  rcases X0 n 0 with rfl | hn
  · simp
  · rw [ZI hn, Complex.cpow_ofNat]
    push_cast
    rfl
lemma veV (f : ℕ → ℝ) :
    LSeries (λ n ↦ (f n : ℂ)) 2 = ((∑' n : ℕ, f n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  exact Z4 (viM f)
lemma vgz (f : ℕ → ℝ) (h : LSeriesSummable (λ n ↦ (f n : ℂ)) 2) :
    Summable λ n : ℕ ↦ f n / (n : ℝ) ^ 2 := by
  have : LSeries.term (λ n ↦ (f n : ℂ)) 2 =
      λ n ↦ ((f n / (n : ℝ) ^ 2 : ℝ) : ℂ) := funext (viM f)
  rw [LSeriesSummable, this] at h
  exact Complex.summable_ofReal.mp h
lemma re2 : 1 < (2 : ℂ).re := by norm_num
lemma viC : Summable λ n : ℕ ↦ Real.log n / (n : ℝ) ^ 2 := by
  refine vgz (λ n ↦ Real.log n) ?_
  have := (LSeriesSummable_vonMangoldt re2).convolution (LSeriesSummable_one_iff.mpr re2)
  rw [convolution_vonMangoldt_const_one] at this
  convert this using 2 with n
  simp [Complex.natCast_log]
lemma vjs :
    (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2) * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) =
      ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 := by
  have h := LSeries_convolution' (LSeriesSummable_vonMangoldt re2)
    (LSeriesSummable_one_iff.mpr re2)
  rw [convolution_vonMangoldt_const_one] at h
  have e1 := veV (λ n ↦ (Λ n : ℝ))
  have e2 := veV (λ _ ↦ (1 : ℝ))
  have e3 := veV (λ n : ℕ ↦ Real.log n)
  have h1 : (1 : ℕ → ℂ) = λ _ ↦ ((1 : ℝ) : ℂ) := by ext; simp
  have h3 : (λ n : ℕ ↦ Complex.log n) = λ n : ℕ ↦ ((Real.log n : ℝ) : ℂ) := by
    ext n; simp [Complex.natCast_log]
  rw [h1, h3, e1, e2, e3] at h
  exact_mod_cast h.symm
lemma vjq {c y : ℝ} (hc : 2 ≤ c) (hcy : c ≤ y) :
    Real.log y / y ^ 2 ≤ Real.log c / c ^ 2 := by
  have zz : 0 < c := by linarith
  have r2 : 0 < y := by linarith
  have hL : 2 / 3 ≤ Real.log c := by
    have := Ql (by norm_num) hc
    linarith [Z7]
  have b2 : Real.log y - Real.log c ≤ y / c - 1 := by
    rw [← Zr r2.ne' zz.ne']
    exact Q7 (by positivity)
  have b72 : (Real.log y - Real.log c) * c ≤ y - c := by
    have : y / c - 1 = (y - c) / c := by field_simp
    rw [this, le_div_iff₀ zz] at b2; exact b2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ y - c := by linarith
  have : (y - c) * c ≤ Real.log c * (y - c) * (y + c) := by
    have : c ≤ Real.log c * (y + c) := by nlinarith
    nlinarith
  nlinarith
noncomputable def G2 (x : ℝ) : ℝ := (Real.log x + 1) / x
lemma vgH {t : ℝ} (ht : 0 < t) :
    HasDerivAt G2 (-(Real.log t / t ^ 2)) t := by
  have h1 : HasDerivAt (λ x ↦ Real.log x + 1) (t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').add_const 1
  have := h1.div (hasDerivAt_id' t) ht.ne'
  unfold G2
  convert this using 1
  all_goals try with_reducible_and_instances rfl
  field_simp
  ring
lemma vjr {x : ℝ} (hx : 2 ≤ x) :
    Real.log (x + 1) / (x + 1) ^ 2 ≤ G2 x - G2 (x + 1) := by
  obtain ⟨c, hc, ug⟩ := exists_hasDerivAt_eq_slope G2 (λ t ↦ -(Real.log t / t ^ 2))
    (by linarith : x < x + 1)
    (λ t ht ↦ (vgH (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (λ t ht ↦ vgH (by linarith [ht.1]))
  have : G2 x - G2 (x + 1) = Real.log c / c ^ 2 := by
    rw [show x + 1 - x = 1 by ring, div_one] at ug
    linarith
  rw [this]
  exact vjq (by linarith [hc.1]) hc.2.le
lemma vjh {x : ℝ} (hx : 1 ≤ x) : 0 ≤ G2 x := by
  unfold G2
  have := Qs hx
  have : 0 < x := by linarith
  positivity
lemma vjn (K : ℕ) (hK : 3 ≤ K) :
    ∑' i : ℕ, Real.log ((i + K : ℕ) : ℝ) / (((i + K : ℕ) : ℝ)) ^ 2 ≤ G2 ((K : ℝ) - 1) := by
  have ny : (3 : ℝ) ≤ K := by exact_mod_cast hK
  refine Real.tsum_le_of_sum_range_le (λ i ↦ ?_) (λ M ↦ ?_)
  · have : (1 : ℝ) ≤ ((i + K : ℕ) : ℝ) := by push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have := Qs this
    positivity
  · have rv := Xf (λ i : ℕ ↦ G2 ((K : ℝ) - 1 + i)) M
    simp only [Nat.cast_zero, add_zero] at rv
    have hG : 0 ≤ G2 ((K : ℝ) - 1 + M) :=
      vjh (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
    refine Qc (Qt (λ i _ ↦ ?_)) (le_of_eq_of_le rv (by linarith))
    have hx : (2 : ℝ) ≤ (K : ℝ) - 1 + i := by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have := vjr hx
    push_cast
    rw [show (K : ℝ) - 1 + ((i : ℝ) + 1) = (K : ℝ) - 1 + i + 1 by ring,
      show (i : ℝ) + K = (K : ℝ) - 1 + i + 1 by ring]
    exact this
lemma vjw : ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 ≤ 0.962 := by
  obtain ⟨l2, l3, l5, -, -, -, -, -⟩ := ConstantsAux.viH
  have hD := (viC.sum_add_tsum_nat_add 7).symm
  have tr := vjn 7 (by norm_num)
  simp only [Q9, XM] at hD
  norm_num at hD tr
  unfold G2 at tr
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num]; simp [Qu, Qn]
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num]; simp [Qu, Qn]
  rw [hD]
  norm_num [e4, e6] at tr ⊢
  linarith
lemma vjv : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 ≤ 0.6 := by
  have a0 := vjs
  have hZ : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hD := vjw
  have hS : 0 ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 :=
    Zb λ n ↦ QB vonMangoldt_nonneg (by positivity)
  rw [hZ] at a0
  have r4 : (1.643 : ℝ) ≤ π ^ 2 / 6 := by
    nlinarith [Real.pi_gt_d2, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le]
  set S := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2
  by_contra h
  have h' := (not_le.mp h).le
  nlinarith [Qw h' r4 (by norm_num) hS]
end Erdos985.Analytic.BoundsAux
namespace Erdos985.Analytic
open Complex BoundsAux
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic
end
section
open Complex Filter Topology Set
namespace Erdos985.Analytic.BoundsAux
noncomputable def rD (x : ℝ) : ℝ := deriv (Real.log ∘ Real.Gamma) x
lemma veS {x : ℝ} (hx : 0 < x) : digamma (x : ℂ) = (rD x : ℂ) := by
  have f1 : ∀ m : ℕ, (x : ℂ) ≠ -m := λ m h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have sl : ∀ m : ℕ, x ≠ -m := λ m h ↦ by linarith [m.cast_nonneg (α := ℝ)]
  have h1 := ((Complex.differentiableAt_Gamma _ f1).hasDerivAt).comp_ofReal
  have h2 := ((Real.differentiableAt_Gamma sl).hasDerivAt).ofReal_comp
  have k6 : (λ t : ℝ ↦ Complex.Gamma (t : ℂ)) = λ t ↦ ((Real.Gamma t : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [k6] at h1
  have hd := h1.unique h2
  rw [digamma_def, logDeriv_apply, hd, Complex.Gamma_ofReal, rD, Function.comp_def,
    deriv.log (Real.differentiableAt_Gamma sl) (Real.Gamma_pos_of_pos hx).ne']
  push_cast
  rfl
lemma veX {x : ℝ} (hx : 1 < x) : Real.log (x - 1) ≤ rD x ∧ rD x ≤ Real.log x := by
  let f := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have nx (y : ℝ) (hy : 0 < y) : f (y + 1) = f y + Real.log y := by
    simp only [f, Function.comp_apply, Real.Gamma_add_one hy.ne',
      Qu hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have fh {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ f y := by
    refine ((Real.differentiableAt_Gamma ?_).log (Real.Gamma_ne_zero ?_)) <;>
    exact λ m ↦ QH (by linarith [m.cast_nonneg (α := ℝ)])
  constructor
  · refine (Q8 ?_).trans (hc.slope_le_deriv (mem_Ioi.mpr (by linarith : (0:ℝ) < x - 1))
      (mem_Ioi.mpr (by linarith : (0:ℝ) < x)) (by linarith) (fh (by linarith)))
    rw [slope_def_field, show x - (x - 1) = (1:ℝ) by ring, div_one]
    have := nx (x - 1) (by linarith)
    rw [show x - 1 + 1 = x by ring] at this
    linarith
  · refine (hc.deriv_le_slope (mem_Ioi.mpr (by linarith : (0:ℝ) < x))
      (mem_Ioi.mpr (by linarith : (0:ℝ) < x + 1)) (by linarith) (fh (by linarith))).trans
      (Q8 ?_)
    rw [slope_def_field, show x + 1 - x = (1:ℝ) by ring, div_one, nx x (by linarith)]
    ring
lemma vgk {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log a - Real.log b ≤ a / b - 1 := by
  rw [← Zr ha.ne' hb.ne']
  exact Q7 (by positivity)
lemma vil {x : ℝ} (hx : 0 < x) :
    Tendsto (λ n : ℕ ↦ rD (x + n) - rD (1 + n)) atTop (𝓝 0) := by
  have hC := tendsto_const_div_atTop_nhds_zero_nat (x + 4)
  have w0 := hC.neg
  rw [neg_zero] at w0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' w0 hC ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have r6 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨l1, -⟩ := veX (x := x + n) (by linarith)
    obtain ⟨-, u2⟩ := veX (x := 1 + n) (by linarith)
    have := vgk (a := 1 + n) (b := x + n - 1) (by linarith) (by linarith)
    have hq : (1 + n) / (x + n - 1) - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have r6 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨-, u1⟩ := veX (x := x + n) (by linarith)
    obtain ⟨l2, -⟩ := veX (x := 1 + n) (by linarith)
    rw [show 1 + (n : ℝ) - 1 = n by ring] at l2
    have := vgk (a := x + n) (b := n) (by linarith) (by linarith)
    have hq : (x + n) / n - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith)]
      exact Qp (by linarith) (by linarith)
    linarith
lemma norm_term_le {w : ℂ} (hw : 1 / 2 < w.re) (k : ℕ) :
    ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)‖ ≤ 2 * (‖w‖ + 1) / ((k : ℝ) + 1) ^ 2 := by
  have tb : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have f3 : ((k : ℝ) + 1) / 2 ≤ ‖(k : ℂ) + w‖ := by
    refine Qc ?_ (Xd _)
    simp
    linarith [k.cast_nonneg (α := ℝ)]
  have hkw : ((k : ℂ) + w) ≠ 0 := by
    intro h; rw [h, norm_zero] at f3; linarith [k.cast_nonneg (α := ℝ)]
  rw [div_sub_div _ _ tb hkw, norm_div, norm_mul]
  have e1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
  rw [e1]
  have ei : ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ ≤ ‖w‖ + 1 := by
    rw [show 1 * ((k : ℂ) + w) - (k + 1) * 1 = w - 1 by ring]
    exact (ZA _ _).trans (by simp)
  have db : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ ‖w‖ + 1 := by positivity
  calc ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ * ((k : ℝ) + 1) ^ 2
      ≤ (‖w‖ + 1) * ((k : ℝ) + 1) ^ 2 := by gcongr
    _ ≤ 2 * (‖w‖ + 1) * (((k : ℝ) + 1) * ‖(k : ℂ) + w‖) := by
      nlinarith [Qa f3 (by positivity : 0 ≤ 2 * (‖w‖ + 1) * ((k : ℝ) + 1))]
lemma vey : Summable λ k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
  have := (Zg 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this
lemma vgJ {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable λ k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w) := by
  refine ZE ?_ (norm_term_le hw)
  exact (vey.mul_left (2 * (‖w‖ + 1))).congr (λ k ↦ by ring)
lemma vgQ {x : ℝ} (hx : 1 / 2 < x) :
    HasSum (λ k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) (digamma x - digamma 1) := by
  have a1 : 0 < x := by linarith
  have nk : ∀ m : ℕ, (x : ℂ) ≠ -m := λ m h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have vu : ∀ m : ℕ, (1 : ℂ) ≠ -m := λ m h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have eh : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) =
      (digamma x - digamma 1) - (digamma ((x + n : ℝ) : ℂ) - digamma ((1 + n : ℝ) : ℂ)) := by
    intro n
    push_cast
    rw [digamma_apply_add_nat nk n, digamma_apply_add_nat vu n, Zy]
    simp only [one_div, add_comm (1 : ℂ), add_comm (x : ℂ)]
    ring
  have hs := vgJ (w := (x : ℂ)) (by simpa using hx)
  rw [hs.hasSum_iff_tendsto_nat]
  simp_rw [eh]
  rw [show nhds (digamma (x : ℂ) - digamma 1) = nhds (digamma (x : ℂ) - digamma 1 - 0) by simp]
  refine QP.sub ?_
  have : (λ n : ℕ ↦ digamma ((x + n : ℝ) : ℂ) - digamma ((1 + n : ℝ) : ℂ)) =
      λ n : ℕ ↦ ((rD (x + n) - rD (1 + n) : ℝ) : ℂ) := by
    funext n
    rw [veS (by positivity), veS (by positivity)]
    push_cast; ring
  rw [this, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
  exact (Complex.continuous_ofReal.tendsto _).comp (vil a1)
lemma vfC :
    DifferentiableOn ℂ digamma {z : ℂ | 0 < z.re} := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt Qd ZH
  have f1 : ∀ z ∈ {z : ℂ | 0 < z.re}, ∀ m : ℕ, z ≠ -m := λ z hz m h ↦ by
    rw [h] at hz; simp at hz; linarith [m.cast_nonneg (α := ℝ)]
  have hG : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := λ z hz ↦
    (Complex.differentiableAt_Gamma z (f1 z hz)).differentiableWithinAt
  have : digamma = λ z ↦ deriv Gamma z / Gamma z := by
    funext z; rw [digamma_def, logDeriv_apply]
  rw [this]
  exact (hG.deriv ho).div hG (λ z hz ↦ Complex.Gamma_ne_zero_of_re_pos hz)
lemma vfg (R : ℝ) :
    DifferentiableOn ℂ (λ z ↦ ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)))
      ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 R) := by
  refine differentiableOn_tsum_of_summable_norm (u := λ k : ℕ ↦ 2 * (R + 1) / ((k : ℝ) + 1) ^ 2)
    (F := λ (k : ℕ) (z : ℂ) ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
    ?_ (λ k ↦ ?_) ((isOpen_lt Qd ZH).inter Metric.isOpen_ball)
    (λ k z hz ↦ ?_)
  · exact (vey.mul_left (2 * (R + 1))).congr (λ k ↦ by ring)
  · intro z hz
    have sy : (k : ℂ) + z ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re h
      have h2 : 1 / 2 < z.re := hz.1
      simp only [add_re, natCast_re, zero_re] at h1
      linarith [k.cast_nonneg (α := ℝ)]
    have : DifferentiableAt ℂ (λ z : ℂ ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) z := by
      fun_prop (disch := exact sy)
    exact this.differentiableWithinAt
  · refine (norm_term_le hz.1 k).trans ?_
    have hz2 : ‖z‖ < R := by simpa using hz.2
    gcongr
lemma vhm :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), (digamma z - digamma 1) =
      ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) := by
  let u : ℕ → ℂ := λ n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hu : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Qe (λ n ↦ ?_)⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ))
      rw [add_zero] at this
      have := (Complex.continuous_ofReal.tendsto _).comp this
      simpa [u, Function.comp_def] using this
    · simp only [mem_compl_iff, mem_singleton_iff, u]
      intro h
      have h1 := congrArg Complex.re h
      simp only [ofReal_re, one_re] at h1
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine hu.frequently (Frequently.of_forall (λ n ↦ ?_))
  have hx : 1 / 2 < (1 + 1 / ((n : ℝ) + 1)) := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact (vgQ hx).tsum_eq.symm
theorem vgs {w : ℂ} (hw : 1 / 2 < w.re) :
    HasSum (λ k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)) (digamma w - digamma 1) := by
  have hUo : IsOpen ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    (isOpen_lt Qd ZH).inter Metric.isOpen_ball
  have hUc : IsPreconnected ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).isPreconnected
  have hF : DifferentiableOn ℂ (λ z ↦ digamma z - digamma 1)
      ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) := by
    refine (vfC.mono (λ z hz ↦ ?_)).sub_const _
    have h : 1 / 2 < z.re := hz.1
    show 0 < z.re
    linarith
  have h1U : (1 : ℂ) ∈ ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ⟨by norm_num, by rw [QT, dist_zero_right, norm_one]; linarith [norm_nonneg w]⟩
  have k6 := (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    ((vfg _).analyticOnNhd hUo) hUc h1U vhm
  have hwU : w ∈ ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) := ⟨hw, by simp⟩
  have := k6 hwU
  simp only at this
  rw [this]
  exact (vgJ hw).hasSum
end Erdos985.Analytic.BoundsAux
end
section
open Filter Topology
namespace Erdos985.Analytic.BoundsAux
noncomputable def tau (x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x)
  else if m = 1 then (1 - 1 / x) / 3 - (1 - 1 / x - 1 / x * Real.log x)
  else (1 - 1 / x) / (2 + m) - ((1 / x) ^ m / (m * (m - 1)) + 1 / m - (1 / x) / (m - 1))
lemma vjo (y p M K : ℝ) (i5 : 0 ≤ p) (hp : p ≤ y) (hK : 0 ≤ K) (hM : 2 * (K + 1) ≤ M) :
    -(1 / 2) * (1 / ((K + 1) * (K + 2))) ≤
      (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1)) := by
  have h1 : M - 1 ≠ 0 := by intro h; linarith
  have h2 : M ≠ 0 := by intro h; linarith
  have h3 : 2 + M ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  have e : (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1))
      - -(1 / 2) * (1 / ((K + 1) * (K + 2))) =
      ((M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K) + (K + 1) * (K + 2) * (4 * M - 4) * y
        + 2 * (K + 1) * (K + 2) * (M + 2) * (y - p)) / (2 * M * (K + 1) * (K + 2) * (M - 1) * (2 + M)) := by
    field_simp
    ring
  rw [← QX, e]
  have hy : 0 ≤ y := i5.trans hp
  apply QB
  · have : 0 ≤ M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K := by nlinarith
    have : 0 ≤ (M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K) := Qk (by linarith) this
    have : 0 ≤ (K + 1) * (K + 2) * (4 * M - 4) * y :=
      Qk (Qk (by positivity) (by linarith)) hy
    have : 0 ≤ 2 * (K + 1) * (K + 2) * (M + 2) * (y - p) :=
      Qk (Qk (by positivity) (by linarith)) (by linarith)
    linarith
  · have : 0 ≤ M - 1 := by linarith
    have : 0 ≤ M := by linarith
    positivity
lemma vji (y p K : ℝ) (i5 : 0 ≤ p) (hy : 0 ≤ y) (hK : 0 ≤ K) :
    (1 - y) / (2 + 2 * (K + 1)) - (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1))
      - y / (2 * (K + 1) - 1)) ≤ (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))) := by
  have h1 : 2 * K + 1 ≠ 0 := by intro h; linarith
  have vu : 2 * (K + 1) - 1 ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  have e : (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))) - ((1 - y) / (2 + 2 * (K + 1)) -
      (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1)) - y / (2 * (K + 1) - 1))) =
      (K * p + 3 * K * y + 2 * p) / (2 * (K + 1) * (K + 2) * (2 * K + 1)) := by
    field_simp
    ring
  rw [← QX, e]
  positivity
lemma vjj (y p K : ℝ) (i5 : 0 ≤ p) (hy : 0 ≤ y) (hK : 0 ≤ K) :
    (1 - y) / (2 + (2 * (K + 1) + 1)) - (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1))
      + 1 / (2 * (K + 1) + 1) - y / (2 * (K + 1) + 1 - 1))
      ≤ 3 * y / 4 * (1 / ((K + 1) * (K + 2))) := by
  have h1 : 2 * K + 3 ≠ 0 := by intro h; linarith
  have h2 : 2 * K + 5 ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  have e : 3 * y / 4 * (1 / ((K + 1) * (K + 2))) - ((1 - y) / (2 + (2 * (K + 1) + 1)) -
      (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1)) + 1 / (2 * (K + 1) + 1)
        - y / (2 * (K + 1) + 1 - 1))) =
      (4 * K ^ 2 * p + 8 * K ^ 2 + 18 * K * p + 6 * K * y + 24 * K + 20 * p + 9 * y + 16) /
        (4 * (K + 1) * (K + 2) * (2 * K + 3) * (2 * K + 5)) := by
    field_simp
    ring
  rw [← QX, e]
  positivity
lemma vjg (x : ℝ) (hx : 1 ≤ x) (k : ℕ) (m : ℕ) (hm : 2 * (k + 1) ≤ m) :
    -(1 / 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ tau x m := by
  have g0 : m ≠ 0 := by omega
  have be : m ≠ 1 := by omega
  simp only [tau, g0, be, ite_false]
  have r2 : 0 < 1 / x := by positivity
  have ni : 1 / x ≤ 1 := by rw [Zi (by linarith)]; exact hx
  exact vjo _ _ _ _ (by positivity) (pow_le_of_le_one r2.le ni g0) (Qj k)
    (by exact_mod_cast hm)
lemma vhB (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    tau x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have g0 : 2 * (k + 1) ≠ 0 := by omega
  have be : 2 * (k + 1) ≠ 1 := by omega
  simp only [tau, g0, be, ite_false]
  have r2 : 0 < 1 / x := by positivity
  have := vji (1 / x) ((1 / x) ^ (2 * (k + 1))) k (by positivity) r2.le (Qj k)
  push_cast
  exact this
lemma vja (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    tau x (2 * (k + 1) + 1) ≤ 3 * (1 / x) / 4 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have g0 : 2 * (k + 1) + 1 ≠ 0 := by omega
  have be : 2 * (k + 1) + 1 ≠ 1 := by omega
  simp only [tau, g0, be, ite_false]
  have r2 : 0 < 1 / x := by positivity
  have := vjj (1 / x) ((1 / x) ^ (2 * (k + 1) + 1)) k (by positivity) r2.le
    (Qj k)
  push_cast
  exact this
lemma vdh : HasSum (λ k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (λ k ↦ by positivity)]
  have se : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    have := Xf (λ i : ℕ ↦ 1 / ((i : ℝ) + 1)) n
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at this
    rw [← this]
    refine Zw rfl (λ i _ ↦ ?_)
    field_simp
    ring
  simp_rw [se]
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  simpa using this
theorem vih (x : ℝ) (hx : 1 ≤ x) (a : ℕ) (ha : a ≤ 1) :
    Summable (λ k : ℕ ↦ tau x (2 * k + a)) ∧
      |∑' k : ℕ, tau x (2 * k + a)| ≤ Real.log x + 1 := by
  set y := 1 / x with hy
  have r2 : 0 < y := by positivity
  have ni : y ≤ 1 := by rw [hy, Zi (by linarith)]; exact hx
  have hL : 0 ≤ Real.log x := Qs hx
  have hL1 : 1 - y ≤ Real.log x := by
    have := Z9 (by linarith : 0 < x)
    rwa [hy, one_div]
  set u : ℕ → ℝ := λ k ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) with hu
  have i2 : ∀ k, 0 ≤ u k := λ k ↦ by positivity
  set B : ℝ := if a = 0 then (3 * y - 1) / 2 else 3 * y / 4 with hB
  have nm : ∀ k : ℕ, tau x (2 * (k + 1) + a) ≤ B * u k := by
    intro k
    rcases Xj.mp ha with rfl | rfl
    · simp only [hB, ↓reduceIte]; exact vhB x hx k
    · simp only [hB, one_ne_zero, ite_false]; exact vja x hx k
  have j4 : ∀ k : ℕ, -(1 / 2) * u k ≤ tau x (2 * (k + 1) + a) :=
    λ k ↦ vjg x hx k _ (by omega)
  have hB1 : |B| ≤ 1 := by
    rw [hB]; split_ifs <;> rw [Xc] <;> constructor <;> linarith
  have hg : Summable (λ k : ℕ ↦ tau x (2 * (k + 1) + a)) := by
    refine ZE vdh.summable (λ k ↦ ?_)
    rw [Real.norm_eq_abs, Xc]
    have h1 := nm k
    have h2 := j4 k
    have h3 : B * u k ≤ u k := by
      have := (Xc.mp hB1).2
      nlinarith [i2 k]
    constructor <;> nlinarith [i2 k]
  have hS : Summable (λ k : ℕ ↦ tau x (2 * k + a)) := by
    exact (Zg 1).mp hg
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have e1 : (λ k : ℕ ↦ tau x (2 * (k + 1) + a)) = λ k : ℕ ↦ tau x (2 * (k + 1) + a) := rfl
  have a3 : ∑' k : ℕ, tau x (2 * (k + 1) + a) ≤ B := by
    have := Zu nm hg (vdh.summable.mul_left B)
    rwa [QK, vdh.tsum_eq, mul_one] at this
  have bj : -(1 / 2) ≤ ∑' k : ℕ, tau x (2 * (k + 1) + a) := by
    have := Zu j4 (vdh.summable.mul_left _) hg
    rwa [QK, vdh.tsum_eq, mul_one] at this
  rcases Xj.mp ha with rfl | rfl
  · simp only [hB, ite_true] at a3
    simp only [mul_zero, add_zero, tau, ite_true] at a3 bj ⊢
    rw [← hy] at *
    rw [Xc]; constructor <;> linarith
  · simp only [hB, one_ne_zero, ite_false] at a3
    simp only [mul_zero, zero_add, tau, ite_true, one_ne_zero, ite_false] at a3 bj ⊢
    rw [← hy] at *
    have hyL : y * Real.log x ≤ Real.log x := by nlinarith
    rw [Xc]; constructor <;> nlinarith [Qk r2.le hL]
end Erdos985.Analytic.BoundsAux
end
section
open Complex MeasureTheory Filter Topology
namespace Erdos985.Analytic.BoundsAux
lemma vgE {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (λ k : ℕ ↦ 1 / (2 + ((2 * k + vbK χ : ℕ) : ℂ))
        - 1 / (s + ((2 * k + vbK χ : ℕ) : ℂ)))
      (vaR χ s - vaR χ 2) := by
  have f4 : (0 : ℝ) ≤ (vbK χ : ℝ) := Qj _
  have hw : 1 / 2 < ((s + (vbK χ : ℂ)) / 2).re := by
    simp only [div_re, add_re, natCast_re, re_ofNat]
    norm_num
    linarith
  have rj : 1 / 2 < ((2 + (vbK χ : ℂ)) / 2).re := by
    simp only [div_re, add_re, natCast_re, re_ofNat]
    norm_num
    linarith
  have h := ((vgs hw).sub (vgs rj)).mul_left (1 / 2)
  unfold vaR
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  · funext k
    have hh (u z : ℂ) : 1 / 2 * (1 / (u + z / 2)) = 1 / (2 * u + z) := by
      rw [XT]; congr 1; ring
    rw [show (1 / 2 : ℂ) * (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (s + (vbK χ : ℂ)) / 2)
        - (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (2 + (vbK χ : ℂ)) / 2)))
        = 1 / 2 * (1 / ((k : ℂ) + (2 + (vbK χ : ℂ)) / 2))
          - 1 / 2 * (1 / ((k : ℂ) + (s + (vbK χ : ℂ)) / 2)) by ring, hh, hh]
    push_cast
    congr 1 <;> congr 1 <;> ring
  · ring
noncomputable def vdx (x : ℕ) (m : ℕ) (t : ℝ) : ℂ :=
  (1 / (2 + (m : ℂ)) - 1 / (((2 : ℂ) + t * I) + (m : ℂ))) * (x : ℂ) ^ ((2 : ℂ) + t * I)
    / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))
lemma viN (x m : ℕ) (t : ℝ) : vdx x m t =
    1 / (2 + (m : ℂ)) * ((x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))
    - (x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h0 : (2 : ℂ) + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1 : (2 : ℂ) + t * I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (2 : ℂ) + t * I + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (2 : ℂ) + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  unfold vdx
  rw [Xx]
  field_simp
lemma hw_m (m : ℕ) : (-(m : ℂ)).re < 2 := by
  simp only [neg_re, natCast_re]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
lemma vfK (x : ℕ) (hx : 1 ≤ x) (m : ℕ) : Integrable (vdx x m) := by
  have a1 : (0 : ℝ) < x := by exact_mod_cast hx
  have hK := PerronAux.vdK (x := (x : ℝ)) (c := 2) a1 QZ
  have hP := PerronAux.vcm (x := (x : ℝ)) (c := 2) a1 QZ (hw_m m)
  simp only [ofReal_natCast, ofReal_ofNat] at hK hP
  rw [show vdx x m = _ from funext (viN x m)]
  exact (hK.const_mul _).sub hP
lemma vik (x : ℕ) (hx : 1 ≤ x) (m : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, vdx x m t = (tau x m : ℂ) := by
  have a1 : (0 : ℝ) < x := by exact_mod_cast hx
  have f9 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hK := PerronAux.vdK (x := (x : ℝ)) (c := 2) a1 QZ
  have hP := PerronAux.vcm (x := (x : ℝ)) (c := 2) a1 QZ (hw_m m)
  have hC := viI (x : ℝ) 2 a1 QZ
  simp only [ofReal_natCast, ofReal_ofNat] at hK hP hC
  rw [show vdx x m = _ from funext (viN x m), Wb (hK.const_mul _) hP,
    integral_const_mul, mul_sub, mul_left_comm, hC,
    ZK           (show (0 : ℝ) ≤ 1 - 1 / (x : ℝ) by
      rw [QX, Zi a1]; exact f9)]
  rcases m with _ | _ | m
  · have hR := veJ (x : ℝ) 2 f9 QZ (-((0 : ℕ) : ℂ)) (by simp)
    simp only [ofReal_natCast, ofReal_ofNat] at hR
    rw [hR]
    simp only [tau, ↓reduceIte]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hR := vga (x : ℝ) 2 f9 QZ (-((0 + 1 : ℕ) : ℂ)) (by simp)
    simp only [ofReal_natCast, ofReal_ofNat] at hR
    rw [hR]
    simp only [tau, ↓reduceIte, zero_add, one_ne_zero]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hM : (2 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have k4 : -((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have i3 : -((m + 1 + 1 : ℕ) : ℂ) ≠ -1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hR := veO (x : ℝ) 2 f9 QZ _ (hw_m (m + 1 + 1)) k4 i3
    simp only [ofReal_natCast, ofReal_ofNat] at hR
    rw [hR]
    have h0 : m + 1 + 1 ≠ 0 := by omega
    have h1 : m + 1 + 1 ≠ 1 := by omega
    simp only [tau, h0, h1, ↓reduceIte]
    rw [cpow_neg, cpow_natCast, cpow_neg_one]
    push_cast
    have e1 : (m : ℂ) + 1 + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e2 : (m : ℂ) + 1 + 1 - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e3 : (2 : ℂ) + ((m : ℂ) + 1 + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e4 : -((m : ℂ) + 1 + 1) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e5 : 1 + -((m : ℂ) + 1 + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e6 : (x : ℂ) ^ (m + 1 + 1) ≠ 0 := Zh _ hxC
    simp only [one_div, inv_pow]
    field_simp
    ring
lemma viG (x m : ℕ) (t : ℝ) :
    ‖vdx x m t‖ ≤ 1 / (2 + m) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h0 : (2 : ℂ) + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1 : (2 : ℂ) + t * I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (2 : ℂ) + t * I + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (2 : ℂ) + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e : vdx x m t = (((2 : ℂ) + t * I - 2) / ((2 : ℂ) + t * I)) * (1 / (2 + (m : ℂ))) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))) := by
    unfold vdx
    rw [Xx]
    field_simp
    ring
  rw [e, norm_mul, norm_mul]
  have hq : ‖((2 : ℂ) + t * I - 2) / ((2 : ℂ) + t * I)‖ ≤ 1 := by
    rw [norm_div, Zi (Qi.mpr h0)]
    have : (2 : ℂ) + t * I - 2 = t * I := by ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have := Q0 ((2 : ℂ) + t * I)
    simpa using this
  have hn : ‖1 / (2 + (m : ℂ))‖ = 1 / (2 + m) := by
    rw [norm_div, norm_one]
    congr 1
    exact_mod_cast Complex.norm_natCast (2 + m)
  rw [hn]
  have := norm_nonneg ((x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1)))
  have : 0 ≤ 1 / (2 + (m : ℝ)) := by positivity
  calc _ ≤ 1 * (1 / (2 + (m : ℝ))) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := by gcongr
    _ = _ := by ring
lemma viX (k m : ℕ) (hkm : k ≤ m) :
    (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m) ≤ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have b78 : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have e : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) = ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((k : ℝ) + 1) := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2) + (-1) by norm_num, Zf hk, Real.rpow_neg_one]
    ring
  rw [e]
  apply div_le_div₀ (by positivity) _ hk (by linarith)
  exact QJ hk (by linarith) (by norm_num)
lemma vhV : Summable λ k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have := (Zg 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
  simpa using this
end Erdos985.Analytic.BoundsAux
namespace Erdos985.Analytic
open BoundsAux
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.ZeroSumAux
open Complex ArithmeticFunction
open scoped Classical
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic.ZeroSumAux
end
section
namespace Erdos985.Analytic.ZeroSumAux
open Complex
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic.ZeroSumAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.PrincipalAux
open Complex
theorem vbv {s : ℂ} (hs : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  have r3 : s ≠ 0 := λ h ↦ by rw [h] at hs; simp at hs; linarith
  intro h
  apply riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero r3, h, zero_div]
theorem vfo : van 1 = 1 := by simp [van]
theorem vbJ {ρ : ℂ} (hρ : van ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  have j8 : ρ ≠ 0 := λ h ↦ by rw [h, vcj] at hρ; exact one_ne_zero hρ
  have cv : ρ ≠ 1 := λ h ↦ by rw [h, vfo] at hρ; exact one_ne_zero hρ
  have hΛ : completedRiemannZeta ρ = 0 := by
    rw [vgV j8 cv] at hρ
    rcases XP.mp hρ with h | h
    · rcases XP.mp h with h | h
      · exact absurd h j8
      · exact absurd (XN.mp h) cv
    · exact h
  constructor
  · by_contra h
    push Not at h
    apply vbv (s := 1 - ρ) (by simp; linarith)
    rw [completedRiemannZeta_one_sub, hΛ]
  · by_contra h
    push Not at h
    exact vbv h hΛ
theorem veB {ρ : ℂ} (hρ : van ρ = 0) : analyticOrderNatAt van ρ ≠ 0 := by
  have m8 : AnalyticOnNhd ℂ van Set.univ :=
    vbs.differentiableOn.analyticOnNhd isOpen_univ
  have h0 : analyticOrderAt van 0 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero.2 (Or.inr (by rw [vcj]; exact one_ne_zero)))]
    exact ENat.zero_ne_top
  have s2 := m8.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (ZN 0) (ZN ρ) h0
  intro hm
  have := Nat.cast_analyticOrderNatAt s2
  rw [hm, Nat.cast_zero, eq_comm, analyticOrderAt_eq_zero] at this
  rcases this with h | h
  · exact h (m8 ρ (ZN _))
  · exact h hρ
theorem vej : Countable {ρ : ℂ // van ρ = 0} := by
  have hs := (vcM vbs (by rw [vcj]; exact one_ne_zero)
    vek).1 1 ZV
  rw [← Set.countable_univ_iff]
  convert hs.countable_support
  symm
  rw [Function.support_eq_univ]
  intro ρ
  have hm := veB ρ.2
  have j8 : (ρ : ℂ) ≠ 0 := λ h ↦ (vbJ ρ.2).1.ne' (by simp [h])
  have : 0 < ‖(ρ : ℂ)‖ := Qi.2 j8
  positivity
theorem vfk (s : ℂ) :
    vaR (1 : DirichletCharacter ℂ 1) s
      = -(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * digamma (s / 2) := by
  simp [vaR, vbK, DirichletCharacter.Even, Wi (isUnit_of_subsingleton _)]
theorem vcv {s : ℂ} (hs : 1 < s.re) :
    deriv riemannZeta s / riemannZeta s
      = deriv van s / van s - 1 / s - 1 / (s - 1)
          - vaR (1 : DirichletCharacter ℂ 1) s := by
  have r3 : 0 < s.re := by linarith
  have kw : s ≠ 0 := λ h ↦ by rw [h] at hs; simp at hs; linarith
  have sm : s ≠ 1 := λ h ↦ by rw [h] at hs; simp at hs
  have b71 : s - 1 ≠ 0 := Qz.mpr sm
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hγ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos r3
  have df : van =ᶠ[nhds s] λ w ↦ w * (w - 1) * (Gammaℝ w * riemannZeta w) := by
    filter_upwards [(isOpen_lt Qd ZH).mem_nhds
      (show s ∈ {w : ℂ | 1 < w.re} from hs)] with w hw
    have k4 : w ≠ 0 := λ h ↦ by rw [h] at hw; simp at hw; linarith
    have i3 : w ≠ 1 := λ h ↦ by rw [h] at hw; simp at hw
    rw [vgV k4 i3, riemannZeta_def_of_ne_zero k4,
      mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]
  have hp : HasDerivAt (λ w : ℂ ↦ w * (w - 1)) (1 * (s - 1) + s * 1) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
  have hd := hp.fun_mul ((StepAAux.hasDerivAt_Gammaℝ r3).fun_mul
    (differentiableAt_riemannZeta sm).hasDerivAt)
  rw [df.deriv_eq, hd.deriv, df.eq_of_nhds, vfk]
  field_simp
  ring
end Erdos985.Analytic.PrincipalAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory IdentityAux
theorem vbJ {ρ : ℂ} (hρ : van ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 :=
  PrincipalAux.vbJ hρ
theorem vgr (x : ℕ) (hx : 1 ≤ x) :
    (((∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = (∑' ρ : {ρ : ℂ // van ρ = 0}, (analyticOrderNatAt van ρ : ℂ) * vcY x ρ)
        + vbi (1 : DirichletCharacter ℂ 1) x
        + ((x : ℂ) / 2 + (Real.log x : ℂ) - 7 / 2 + 3 / (x : ℂ))
        - (1 - 1 / (x : ℂ)) * (deriv riemannZeta 2 / riemannZeta 2) := by
  classical
  set G := vaR (1 : DirichletCharacter ℂ 1) with hG
  set D : ℂ → ℂ := λ z ↦ deriv van z / van z with hD
  set m : {ρ : ℂ // van ρ = 0} → ℂ := λ ρ ↦ (analyticOrderNatAt van ρ : ℂ) with hm
  set c2 : ℂ := deriv riemannZeta 2 / riemannZeta 2 with hc2
  have := PrincipalAux.vej
  have a1 : (0 : ℝ) < x := by exact_mod_cast hx
  have f9 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have r4 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    QL Xp (ofReal_ne_zero.2 Zp.ne')
  have an : ∀ t : ℝ, ((2 : ℂ) + t * I).re = 2 := λ t ↦ by simp
  have w4 : Continuous λ t : ℝ ↦ (2 : ℂ) + t * I :=
    Qd.add (continuous_ofReal.mul Qd)
  have qv : Differentiable ℂ van := vbs
  have jj : ∀ z : ℂ, 1 ≤ z.re → van z ≠ 0 := λ z hz h ↦ by
    linarith [(vbJ h).2]
  obtain ⟨ry, b, hb⟩ := vcM qv (by rw [vcj]; exact one_ne_zero)
    vek
  have w1 : ∀ ρ : {ρ : ℂ // van ρ = 0}, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
    λ ρ ↦ vbJ ρ.2
  let F : {ρ : ℂ // van ρ = 0} → ℝ → ℂ := λ ρ t ↦ m ρ * vbC x ρ t
  have q2 : ∀ ρ, Integrable (F ρ) := λ ρ ↦
    (veL a1 (by linarith [w1 ρ])).const_mul _
  obtain ⟨C, vo, hC⟩ := vfu
  have v8     : Summable λ ρ ↦ ∫ t, ‖F ρ t‖ := by
    refine QD (λ _ ↦ Z1 λ _ ↦ norm_nonneg _)
      (λ ρ ↦ ?_) ((ry (1 / 2) (by norm_num)).mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    have j8 : (ρ : ℂ) ≠ 0 := λ h ↦ (w1 ρ).1.ne' (by simp [h])
    simp only [F, m, norm_mul, Complex.norm_natCast, integral_const_mul]
    calc (analyticOrderNatAt van ρ : ℝ) * ∫ t, ‖vbC x ρ t‖
        ≤ (analyticOrderNatAt van ρ : ℝ) *
            (C * (x : ℝ) ^ (2 : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) :=
          Qa (hC x a1 ρ (w1 ρ).2 j8) (Qj _)
      _ = _ := by ring
  have y9 : ∀ t : ℝ, HasSum (λ ρ ↦ F ρ t) ((D ((2 : ℂ) + t * I) - D 2) * kern x t) := by
    intro t
    obtain ⟨h1s, h1e⟩ := hb ((2 : ℂ) + t * I) (jj _ (by rw [an]; norm_num))
    obtain ⟨h2s, h2e⟩ := hb 2 (jj _ (by norm_num))
    have := (h1s.hasSum.sub h2s.hasSum).mul_right (kern x t)
    convert this using 1
    all_goals try with_reducible_and_instances rfl
    · funext ρ
      simp only [F, m, vbC]
      ring
    · simp only [hD]
      rw [h1e, h2e]
      ring
  have qk : Continuous λ t : ℝ ↦ D ((2 : ℂ) + t * I) := by
    have ug : Continuous (deriv van) := (qv.contDiff (n := 1)).continuous_deriv le_rfl
    exact (ug.comp w4).div (qv.continuous.comp w4)
      (λ t ↦ jj _ (by simp))
  have q8 : Integrable λ t : ℝ ↦ (D ((2 : ℂ) + t * I) - D 2) * kern x t :=
    vgD
      ((qk.sub Qd).aestronglyMeasurable.mul (vbQ a1).1)
      q2 v8 y9
  have ce           : ∫ t : ℝ, (D ((2 : ℂ) + t * I) - D 2) * kern x t
      = ∑' ρ : {ρ : ℂ // van ρ = 0}, m ρ * (-(2 * Real.pi) * vcY x ρ) := by
    rw [show (λ t : ℝ ↦ (D ((2 : ℂ) + t * I) - D 2) * kern x t)
        = λ t ↦ ∑' ρ, F ρ t from funext λ t ↦ (y9 t).tsum_eq.symm,
      ← Zt q2 v8]
    refine Z4 λ ρ ↦ ?_
    have j8 : (ρ : ℂ) ≠ 0 := λ h ↦ (w1 ρ).1.ne' (by simp [h])
    have cv : (ρ : ℂ) ≠ -1 := λ h ↦ by
      have := (w1 ρ).1; rw [h] at this; norm_num at this
    simp only [F]
    rw [integral_const_mul, vho x hx (by linarith [w1 ρ]) j8 cv]
  set a : ℕ → ℂ := λ n ↦ ((Λ n : ℝ) : ℂ) with ha
  have us : Summable λ n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (2 : ℝ) := by
    have hs := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
    refine hs.congr λ n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases X0 n 0 with rfl | hn
    · simp
    · simp [hn, a]
  have hP := PerronKernel.vhU a 2 QZ us x hx
  simp only [ofReal_ofNat] at hP
  have hLS : ∀ z : ℂ, 1 < z.re → LSeries a z = -(D z - 1 / z - 1 / (z - 1) - G z) := λ z hz ↦ by
    have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz
    change LSeries a z = _ at h1
    rw [h1, neg_div, PrincipalAux.vcv hz]
  have a56 : c2 = D 2 - 1 / 2 - 1 / (2 - 1) - G 2 :=
    PrincipalAux.vcv (by norm_num)
  set H : ℝ → ℂ := λ t ↦ LSeries a ((2 : ℂ) + t * I) * (x : ℂ) ^ ((2 : ℂ) + t * I)
    / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) with hH
  have nz : ∀ t : ℝ, H t = LSeries a ((2 : ℂ) + t * I) * kern x t := λ t ↦ by
    simp only [hH, kern, ofReal_natCast]
    ring
  have v7     : Integrable H := by
    have n8 : LSeries.abscissaOfAbsConv a < ((2 : ℝ) : EReal) := by
      refine Q2 (LSeriesSummable.abscissaOfAbsConv_le
        (LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by norm_num))) ?_
      have : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      rw [this]
      exact EReal.coe_lt_coe_iff.2 (by norm_num)
    have b4 : Continuous λ t : ℝ ↦ LSeries a ((2 : ℂ) + t * I) :=
      (LSeries_differentiableOn a).continuousOn.comp_continuous w4
        (λ t ↦ by simp only [Set.mem_ofPred_eq, an]; exact_mod_cast n8)
    set B := ∑' n, ‖LSeries.term a 2 n‖
    have ul  : ∀ t : ℝ, ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ B := λ t ↦ by
      have hs2 := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
      have k6 : (λ n ↦ ‖LSeries.term a ((2 : ℂ) + t * I) n‖)
          = λ n ↦ ‖LSeries.term a 2 n‖ := by
        funext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, an]; simp
      calc ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ ∑' n, ‖LSeries.term a ((2 : ℂ) + t * I) n‖ :=
            XC (by rw [k6]; exact hs2)
        _ = B := by rw [k6]
    have : H = λ t : ℝ ↦ LSeries a ((2 : ℂ) + t * I) * kern x t := funext nz
    rw [this]
    refine Xo ((vbQ a1).norm.const_mul B)
      (b4.aestronglyMeasurable.mul (vbQ a1).1)
      (Qe λ t ↦ ?_)
    rw [norm_mul]
    exact Qb (ul t) (norm_nonneg _)
  set P0 : ℝ → ℂ := λ t ↦ ((x : ℝ) : ℂ) ^ ((2 : ℂ) + t * I) /
    (((2 : ℂ) + t * I - 0) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) with dl
  have y2 : Integrable P0 := by
    have := vdy (x : ℝ) 2 a1 QZ 0 (by simp)
    simp only [ofReal_ofNat] at this
    exact this
  have cd : ∫ t, P0 t = 2 * Real.pi * ((Real.log x : ℂ) - 1 + (x : ℂ) ^ (-1 : ℂ)) := by
    have h := veJ (x : ℝ) 2 f9 QZ 0 rfl
    simp only [ofReal_ofNat, ofReal_natCast] at h
    rw [← h, ← mul_assoc, Z5 r4, one_mul]
    simp [dl]
  have dk : Integrable (vcy x 1) := vdI a1 (by norm_num)
  have cc : ∫ t, vcy x 1 t
      = 2 * Real.pi * ((x : ℂ) ^ (1 : ℂ) / (1 * (1 + 1)) - 1 / 1 + (x : ℂ) ^ (-1 : ℂ) / (1 + 1)) := by
    have h := veO (x : ℝ) 2 f9 QZ 1 (by norm_num) one_ne_zero (by norm_num)
    simp only [ofReal_ofNat, ofReal_natCast] at h
    rw [← h, ← mul_assoc, Z5 r4, one_mul]
    simp [vcy]
  have hF2 : (λ t : ℝ ↦ (G ((2 : ℂ) + t * I) - G 2) * (x : ℂ) ^ ((2 : ℂ) + t * I)
      / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))
      = λ   t : ℝ ↦  H t + (D ((2 : ℂ) + t * I) - D 2) * kern x t - P0 t - vcy x 1 t
          + (c2 + 3 / 2) * kern x t := by
    funext t
    have hz : 1 < ((2 : ℂ) + t * I).re := by rw [an]; norm_num
    have h0 := vgM t
    have h1 := ves t
    have h2 := vfj (ρ := 1) (by norm_num) t
    rw [nz, hLS _ hz, a56]
    simp only [kern, vcy, dl, ofReal_natCast, sub_zero]
    field_simp
    ring
  have ti     : vbi (1 : DirichletCharacter ℂ 1) x = (1 / (2 * Real.pi) : ℂ) *
      ((∫ t, H t) + (∫ t : ℝ, (D ((2 : ℂ) + t * I) - D 2) * kern x t)
        - (∫ t, P0 t) - (∫ t, vcy x 1 t) + (c2 + 3 / 2) * ∫ t, kern x t) := by
    unfold vbi
    rw [← hG, hF2, integral_add _ ((vbQ a1).const_mul _),
      Wb _ dk, Wb _ y2, integral_add v7 q8,
      integral_const_mul]
    · exact v7.add q8
    · exact (v7.add q8).sub y2
    · exact ((v7.add q8).sub y2).sub dk
  have yy : (((∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = ∑ n ∈ Finset.Ioo 0 x, a n * (1 - (n : ℂ) / x) := by
    push_cast
    symm
    refine Finset.sum_subset (λ n hn ↦ ?_) λ n hn r6 ↦ ?_
    · rw [Finset.mem_Ioo] at hn; rw [Zm]; omega
    · have : n = 0 := by rw [Finset.mem_Ioo] at r6; rw [Zm] at hn; omega
      subst this
      simp [a]
  have uo : (((∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = (1 / (2 * Real.pi) : ℂ) * ∫ t, H t := by
    rw [yy, hP]
  have hK := vgI f9
  have u3 : ∑' ρ : {ρ : ℂ // van ρ = 0}, m ρ * (-(2 * Real.pi) * vcY x ρ)
      = -(2 * Real.pi) * ∑' ρ : {ρ : ℂ // van ρ = 0}, m ρ * vcY x ρ := by
    rw [← QK]
    exact Z4 λ ρ ↦ by ring
  rw [ti, uo, ce, u3, hK, cd, cc]
  simp only [ofReal_natCast, cpow_one, cpow_neg_one]
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast a1.ne'
  field_simp
  ring
end Erdos985.Analytic
end
section
open Complex MeasureTheory Filter Topology ArithmeticFunction
namespace Erdos985.Analytic.PrincipalAux
open BoundsAux
theorem vgN (x : ℝ) (hx : 1 ≤ x) :
    Summable (λ k : ℕ ↦ tau x (2 * k)) ∧
      1 - 3 / (2 * x) ≤ ∑' k : ℕ, tau x (2 * k) + Real.log x ∧
      ∑' k : ℕ, tau x (2 * k) + Real.log x ≤ 1 := by
  have nm : ∀ k : ℕ, tau x (2 * (k + 1)) ≤
      (3 * (1 / x) - 1) / 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := λ k ↦
    vhB x hx k
  have j4 : ∀ k : ℕ, -(1 / 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ tau x (2 * (k + 1)) :=
    λ k ↦ vjg x hx k (2 * (k + 1)) le_rfl
  have hS : Summable (λ k : ℕ ↦ tau x (2 * k)) := by
    simpa using (vih x hx 0 (by norm_num)).1
  have hg : Summable (λ k : ℕ ↦ tau x (2 * (k + 1))) :=
    (Zg (f := λ k : ℕ ↦ tau x (2 * k)) 1).mpr hS
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have a3 : ∑' k : ℕ, tau x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2 := by
    have := Zu nm hg (vdh.summable.mul_left _)
    rwa [QK, vdh.tsum_eq, mul_one] at this
  have bj : -(1 / 2) ≤ ∑' k : ℕ, tau x (2 * (k + 1)) := by
    have := Zu j4 (vdh.summable.mul_left _) hg
    rwa [QK, vdh.tsum_eq, mul_one] at this
  have h0 : tau x (2 * 0) = (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x) := by simp [tau]
  rw [h0]
  have e : 3 / (2 * x) = 3 / 2 * (1 / x) := by field_simp
  rw [e]
  constructor <;> linarith
theorem vgx {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℕ)
    (hx : 1 ≤ x) :
    vbi χ x = ((∑' k : ℕ, tau x (2 * k + vbK χ) : ℝ) : ℂ) := by
  obtain ⟨C, vo, hC⟩ := vcQ (δ := 1) (θ := 1 / 2) ZV
    (by norm_num) (by norm_num)
  have a1 : (0 : ℝ) < x := by exact_mod_cast hx
  have c3 : ∀ t : ℝ, (vaR χ (2 + t * I) - vaR χ 2) *
      (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) =
      ∑' k : ℕ, vdx x (2 * k + vbK χ) t := by
    intro t
    have hs : 1 < ((2 : ℂ) + t * I).re := by simp
    exact (((vgE χ hs).mul_right _).div_const _).tsum_eq.symm
  have a5    : ∀ m : ℕ, ∫ t, ‖vdx x m t‖ ≤
      C * (x : ℝ) ^ (2 : ℝ) * ((1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m)) := by
    intro m
    obtain ⟨hQi, hQb⟩ := hC x 2 a1 QZ (-(m : ℂ)) (by
      simp only [neg_re, natCast_re]; norm_num; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    simp only [ofReal_natCast, ofReal_ofNat, norm_neg, Complex.norm_natCast] at hQi hQb
    calc ∫ t : ℝ, ‖vdx x m t‖ ≤ ∫ t : ℝ, 1 / (2 + (m : ℝ)) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ :=
          integral_mono (vfK x hx m).norm (hQi.norm.const_mul _)
            (λ t ↦ viG x m t)
      _ = 1 / (2 + (m : ℝ)) * ∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := integral_const_mul _ _
      _ ≤ 1 / (2 + (m : ℝ)) * (C * (x : ℝ) ^ (2 : ℝ) * (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = _ := by ring
  have wp : Summable (λ k : ℕ ↦ ∫ t, ‖vdx x (2 * k + vbK χ) t‖) := by
    refine QD (λ k ↦ Z1 (λ t ↦ norm_nonneg _))
      (λ k ↦ (a5 _).trans ?_) (vhV.mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    gcongr
    exact viX k _ (by omega)
  have hgp : vbi χ x = (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, ∑' k : ℕ, vdx x (2 * k + vbK χ) t := by
    unfold vbi
    congr 1
    congr 1
    funext t
    exact c3 t
  rw [hgp, ← Zt (λ k ↦ vfK x hx _) wp,
    ← QK]
  simp_rw [vik x hx]
  rw [← Complex.ofReal_tsum]
lemma viW : vbK (1 : DirichletCharacter ℂ 1) = 0 := by
  simp [vbK, DirichletCharacter.Even, Wi (isUnit_of_subsingleton _)]
theorem vgC (x : ℕ) (hx : 1 ≤ x) :
    (vbi (1 : DirichletCharacter ℂ 1) x).im = 0 ∧
    1 - 3 / (2 * (x : ℝ)) ≤ (vbi (1 : DirichletCharacter ℂ 1) x).re + Real.log x ∧
    (vbi (1 : DirichletCharacter ℂ 1) x).re + Real.log x ≤ 1 := by
  rw [vgx _ x hx, viW]
  simp only [add_zero, Complex.ofReal_im, Complex.ofReal_re, true_and]
  have f9 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact (vgN x f9).2
theorem vfL :
    (deriv riemannZeta 2 / riemannZeta 2).im = 0 ∧
    -0.6 ≤ (deriv riemannZeta 2 / riemannZeta 2).re ∧
      (deriv riemannZeta 2 / riemannZeta 2).re ≤ 0 := by
  have key := LSeries_vonMangoldt_eq_deriv_riemannZeta_div re2
  have e : deriv riemannZeta 2 / riemannZeta 2
      = -((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [← veV (λ n ↦ (Λ n : ℝ)), key]; ring
  rw [e]
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.neg_re, Complex.ofReal_re,
    true_and]
  have hS := vjv
  have h0 : 0 ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 :=
    Zb λ n ↦ QB vonMangoldt_nonneg (by positivity)
  constructor <;> linarith
end Erdos985.Analytic.PrincipalAux
end
section
open Real Filter Topology
namespace Erdos985.Analytic.PrincipalAux
lemma vhb {a : ℝ} (ha : 0 < a) :
    2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 ≤ log (1 + a⁻¹) := by
  have h := hasSum_log_one_add_inv ha
  have a3 := sum_le_hasSum (Finset.range 2) (λ k _ ↦ by positivity) h
  simp only [Q9, XM] at a3
  norm_num at a3
  simpa [one_div, inv_pow] using a3
lemma vjd {a : ℝ} (ha : 0 < a) :
    1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2)
      ≤ log (1 + a⁻¹) := by
  refine Qc ?_ (vhb ha)
  rw [← QX]
  have e : 2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 -
      (1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2))
      = (4 * a ^ 2 + 2 * a + 1) * (4 * a ^ 2 + 6 * a + 3) /
        (24 * a ^ 2 * (a + 1) ^ 2 * (2 * a + 1) ^ 3) := by
    field_simp
    ring
  rw [e]
  positivity
noncomputable def vgZ (m : ℕ) : ℝ :=
  (harmonic (m + 1) : ℝ) - log ((m + 1 : ℕ) : ℝ) - (1 / 2) / ((m + 1 : ℕ) : ℝ)
    + (1 / 8) / ((m + 1 : ℕ) : ℝ) ^ 2
lemma viT : Antitone vgZ := by
  refine antitone_nat_of_succ_le (λ m ↦ ?_)
  have ha : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have key := vjd ha
  have b2 : log (((m + 1 + 1 : ℕ) : ℝ)) =
      log ((m + 1 : ℕ) : ℝ) + log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) := by
    rw [← log_mul ha.ne' (by positivity)]
    congr 1
    field_simp
    push_cast
    ring
  simp only [vgZ]
  rw [b2, harmonic_succ (m + 1)]
  push_cast at key ⊢
  have : (1 : ℝ) / (2 * (m + 1)) + 1 / (2 * (m + 1 + 1)) + 1 / (8 * (m + 1 + 1) ^ 2)
      - 1 / (8 * (m + 1) ^ 2) =
      ((m : ℝ) + 1 + 1)⁻¹ + 1 / 2 / (m + 1) - 1 / 2 / (m + 1 + 1)
        + 1 / 8 / (m + 1 + 1) ^ 2 - 1 / 8 / (m + 1) ^ 2 := by
    field_simp; ring
  linarith
lemma vii : Tendsto vgZ atTop (𝓝 eulerMascheroniConstant) := by
  have h1 : Tendsto (λ n : ℕ ↦ (harmonic n : ℝ) - log n - (1 / 2) / n + (1 / 8) / (n : ℝ) ^ 2)
      atTop (𝓝 (eulerMascheroniConstant - 0 + 0)) := by
    refine (XU.sub (tendsto_const_div_atTop_nhds_zero_nat _)).add ?_
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 8 : ℝ)).comp
      (tendsto_pow_atTop (α := ℕ) (n := 2) (by norm_num))
    refine this.congr (λ n ↦ ?_)
    simp
  rw [sub_zero, add_zero] at h1
  exact (tendsto_add_atTop_iff_nat 1).mpr h1
lemma vjf (m : ℕ) : eulerMascheroniConstant ≤ vgZ m :=
  viT.le_of_tendsto vii m
lemma vfc : eulerMascheroniConstant < 0.5774 := by
  refine Q2 (vjf 15) ?_
  have hH : (harmonic 16 : ℝ) = 2436559 / 720720 := by
    norm_num [harmonic, Q9]
  have hl : log ((16 : ℕ) : ℝ) = 4 * log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Qn]; norm_num
  simp only [vgZ]
  norm_num only [Nat.reduceAdd] at hH hl ⊢
  rw [hH, hl]
  linarith [log_two_gt_d9]
lemma vhQ : (1.144 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Zp]
  have h1 : Real.exp 1.144 = Real.exp 1 * Real.exp 0.144 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_bound' (x := 0.144) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  simp [Q9, Nat.factorial] at h2
  rw [h1]
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.pi_gt_d4
  have h5 : 0 < Real.exp 0.144 := QE _
  nlinarith
lemma vfx : 2 + eulerMascheroniConstant - Real.log (4 * Real.pi) < 1 / 20 := by
  rw [Qu (by norm_num) Zp.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Qn]
  have := vfc
  have := vhQ
  have := log_two_gt_d9
  push_cast
  linarith
end Erdos985.Analytic.PrincipalAux
end
section
open Complex
namespace Erdos985.Analytic.PrincipalAux
theorem vip (s : ℂ) : van (1 - s) = van s := by
  simp only [van, completedRiemannZeta₀_one_sub]
  ring
theorem vfm (s : ℂ) :
    HasDerivAt van ((1 * (s - 1) + s * 1) * completedRiemannZeta₀ s
      + s * (s - 1) * deriv completedRiemannZeta₀ s) s := by
  have h := (((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).mul
    (differentiable_completedZeta₀ s).hasDerivAt).add_const 1
  exact h
theorem vfn : deriv van 0 = -completedRiemannZeta₀ 0 := by
  rw [(vfm 0).deriv]; ring
theorem vhM : deriv van 1 = completedRiemannZeta₀ 1 := by
  rw [(vfm 1).deriv]; ring
theorem vbX :
    (2 * completedRiemannZeta₀ 1).re = 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  rw [completedRiemannZeta₀_one]
  have e : Complex.log (4 * (Real.pi : ℂ)) = ((Real.log (4 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  rw [e]
  simp
  ring
end Erdos985.Analytic.PrincipalAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction
theorem veM (x : ℕ) (hx : 1 ≤ x) :
    (vbi (1 : DirichletCharacter ℂ 1) x).im = 0 ∧
    1 - 3 / (2 * (x : ℝ)) ≤ (vbi (1 : DirichletCharacter ℂ 1) x).re + Real.log x ∧
    (vbi (1 : DirichletCharacter ℂ 1) x).re + Real.log x ≤ 1 := by
  exact PrincipalAux.vgC x hx
theorem vdX :
    (deriv riemannZeta 2 / riemannZeta 2).im = 0 ∧
    -0.6 ≤ (deriv riemannZeta 2 / riemannZeta 2).re ∧ (deriv riemannZeta 2 / riemannZeta 2).re ≤ 0 := by
  exact PrincipalAux.vfL
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction
end Erdos985.Analytic
end
section
namespace Schoenfeld
open Complex Erdos985.Analytic Erdos985.Analytic.PrincipalAux ArithmeticFunction
abbrev vaF := {ρ : ℂ // van ρ = 0}
instance : Countable vaF := vej
noncomputable def mult (ρ : vaF) : ℝ := (analyticOrderNatAt van (ρ : ℂ) : ℝ)
lemma vaJ (ρ : vaF) : 0 ≤ mult ρ := Qj _
lemma one_le_mult (ρ : vaF) : 1 ≤ mult ρ := by
  unfold mult
  exact_mod_cast XJ.mpr (veB ρ.2)
theorem vfs {s : ℝ} (hs : 1 < s) :
    (deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ)).im = 0 ∧
      (deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ)).re ≤ 0 := by
  have cy : 1 < (s : ℂ).re := by simpa using hs
  have key := LSeries_vonMangoldt_eq_deriv_riemannZeta_div cy
  have d8 : ∀ n : ℕ, LSeries.term (λ n ↦ (Λ n : ℂ)) (s : ℂ) n
      = (((Λ n : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ) := by
    intro n
    rcases X0 n 0 with rfl | hn
    · simp
    · rw [ZI hn, Complex.ofReal_div, Complex.ofReal_cpow (Qj n)]
      push_cast; rfl
  have hL : LSeries (λ n ↦ (Λ n : ℂ)) (s : ℂ)
      = ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]; exact Z4 d8
  have e : deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ)
      = -((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [← hL, key]; ring
  rw [e]
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.neg_re, Complex.ofReal_re,
    true_and, neg_nonpos]
  exact Zb λ n ↦ QB vonMangoldt_nonneg (by positivity)
theorem vig {a : ℝ} (ha : 2 ≤ a) :
    (deriv van ((a + 1 / 2 : ℝ) : ℂ) / van ((a + 1 / 2 : ℝ) : ℂ)).re
      ≤ Real.log a / 2 - Real.log (2 * Real.pi) / 2 + 12 / 5 / a := by
  set s : ℝ := a + 1 / 2 with no
  have u5 : 1 < s := by linarith
  have a18 : 1 < (s : ℂ).re := by simpa using u5
  have e := vcv a18
  have hD : deriv van (s : ℂ) / van (s : ℂ) = deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ)
      + 1 / (s : ℂ) + 1 / ((s : ℂ) - 1) + vaR (1 : DirichletCharacter ℂ 1) (s : ℂ) := by
    rw [e]; ring
  rw [hD, vfk]
  have hdg : digamma ((s : ℂ) / 2) = ((BoundsAux.rD (s / 2) : ℝ) : ℂ) := by
    rw [show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; ring]
    exact BoundsAux.veS (by linarith)
  have hrD := (BoundsAux.veX (x := s / 2) (by linarith)).2
  obtain ⟨-, hz⟩ := vfs u5
  rw [hdg]
  have e1 : (1 / (s : ℂ)).re = 1 / s := by
    rw [show (1 / (s : ℂ)) = ((1 / s : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have e2 : (1 / ((s : ℂ) - 1)).re = 1 / (s - 1) := by
    rw [show (1 / ((s : ℂ) - 1)) = ((1 / (s - 1) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have e3 : (-(1 / 2) * ((Real.log Real.pi : ℝ) : ℂ) + 1 / 2 * ((BoundsAux.rD (s / 2) : ℝ) : ℂ)).re
      = -(1 / 2) * Real.log Real.pi + 1 / 2 * BoundsAux.rD (s / 2) := by
    rw [show (-(1 / 2) * ((Real.log Real.pi : ℝ) : ℂ) + 1 / 2 * ((BoundsAux.rD (s / 2) : ℝ) : ℂ))
      = (((-(1 / 2) * Real.log Real.pi + 1 / 2 * BoundsAux.rD (s / 2)) : ℝ) : ℂ) by push_cast; ring,
      ofReal_re]
  rw [add_re, add_re, add_re, e1, e2, e3]
  have f4 : 0 < a := by linarith
  have xu : Real.log (s / 2) = Real.log s - Real.log 2 :=
    Zr (by linarith) (by norm_num)
  have hls : Real.log s ≤ Real.log a + 1 / (2 * a) := by
    have h := Q7 (show 0 < s / a by positivity)
    rw [Zr (by linarith) f4.ne'] at h
    have : s / a - 1 = 1 / (2 * a) := by rw [no]; field_simp; ring
    linarith
  have r4 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Qu (by norm_num) Zp.ne'
  have hfr : 1 / s + 1 / (s - 1) + 1 / (4 * a) ≤ 12 / 5 / a := by
    rw [no, div_add_div _ _ (by linarith) (by linarith), div_add_div _ _ (by positivity)
      (by positivity), div_le_div_iff₀ (by positivity) f4]
    nlinarith [XD f4 f4, XD (XD f4 f4) f4]
  have : 1 / (2 * a) / 2 = 1 / (4 * a) := by field_simp; ring
  nlinarith
end Schoenfeld
end

namespace ZM
open Finset Real

/-- Adjacent scales have a rational difference dominated by the sampled kernel. -/
theorem single (s z : ℝ) (hs : 0 < s) (hz : 0 < z) :
    1 / (z^5 + 5/6*s^5) - 1 / (z^5 + 5/6*(7/5*s)^5) ≤
      s^3 / (s^8+z^8) := by
  have poly : 0 ≤ z^5 + 5*s^5 - 11/3*s^2*z^3 := by
    have he : z^5 + 5*s^5 - 11/3*s^2*z^3 =
        5*(s-2/3*z)^2*(s^3 + 4/3*s^2*z + 4/3*s*z^2 + 4/9*z^3) +
        1/81*z^5 + 1/27*s^2*z^3 := by ring
    rw [he]
    positivity
  field_simp
  linarith only [Qk (by positivity : 0 ≤ s^3*z^5) poly,
    show 0 ≤ s^13 by positivity,show 0 ≤ s^5*z^8 by positivity,
    show 0 ≤ s^8*z^5 by positivity,show 0 ≤ s^3*z^10 by positivity,
    Qk (by positivity : 0 ≤ z^5) poly,show 0 ≤ s^10 by positivity,
    show 0 ≤ s^2*z^8 by positivity, show 0 ≤ s^5*z^5 by positivity]

theorem initial (z : ℝ) (hz : 0 < z) :
    1/z^5 ≤ 1/(z^5+5/6*(2:ℝ)^5) + 8/z^8 := by
  have h : 5/6*(2:ℝ)^5*z^3 ≤ 8*(z^5 + 5/6*(2:ℝ)^5) := by
    rcases Zn z 2 with h|h
    · linarith only [pow_le_pow_left₀ hz.le h 3, show 0 ≤ z^5 by positivity]
    · have hh := Qb (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h 2)
        (by positivity : 0 ≤ z^3)
      linarith only [hh,show 0 ≤ z^3 by positivity]
  field_simp
  linarith only [h,Qa h (show 0 ≤ z^5 by positivity)]

noncomputable def bound (s : ℝ) := (147/40)*(2*log s + 43/40)/s

theorem bound_step {s : ℝ} (hs : 2 ≤ s) :
    (21/20)*(2*log s - 27/40)/s + bound (7/5*s) ≤ bound s := by
  have h0 : 0 < s := by linarith
  have hr : log (7/5) ≤ 7/20 := by
    apply (Z2 (by norm_num)).mpr
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/20) 3
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith
  unfold bound
  rw [log_mul (by norm_num) h0.ne']
  field_simp
  linarith

theorem at_two : bound 2 + 8*(1/19) ≤ 5 := by
  unfold bound
  linarith only [Zd]

variable {ι : Type*}
noncomputable def moment (T : Finset ι) (m z : ι → ℝ) (s : ℝ) :=
    ∑ i ∈ T, m i * (1 / (z i ^ 5 + 5/6*s^5))

theorem sampled (T : Finset ι) (m z : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hz : ∀ i, 0 < z i)
    (h2 : ∑ i ∈ T, m i / z i ^ 8 ≤ 1/19)
    (hk : ∀ s : ℝ, 2 ≤ s →
      ∑ i ∈ T, m i * (s^3 / (s^8 + z i ^ 8)) ≤ (21/20)*(2*log s - 27/40)/s) :
    ∑ i ∈ T, m i / z i ^ 5 ≤ 5 := by
  have step (s : ℝ) (hs : 2 ≤ s) (hh : moment T m z (7/5*s) ≤ bound (7/5*s)) :
      moment T m z s ≤ bound s := by
    have h : moment T m z s - moment T m z (7/5*s) ≤ (21/20)*(2*log s - 27/40)/s := by
      unfold moment
      rw [← Zy]
      apply Qc _ (hk s hs)
      apply Qt
      intro i _
      rw [← mul_sub]
      exact Qa (single s _ (by linarith) (hz i)) (hm i)
    linarith only [h,hh,bound_step hs]
  have go (n : ℕ) (s : ℝ) (hs : 2 ≤ s) (ht : ∑ i ∈ T, m i ≤ s + n*(4/5:ℝ)) :
      moment T m z s ≤ bound s := by
    induction n generalizing s with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero] at ht
      have h0 : 0 < s := by linarith
      have h5 : s^2 ≤ 5/6*s^5 := by
        have h := Qa (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hs 3)
          (Qx s)
        linarith only [h, Qx s]
      calc
        _ ≤ (∑ i ∈ T, m i) * (1/s^2) := by
          rw [XX]
          apply Qt
          intro i _
          apply Qa _ (hm i)
          have hi := hz i
          exact Qy (by positivity) (by linarith [show 0 ≤ z i ^ 5 by positivity])
        _ ≤ s*(1/s^2) := Qb ht (by positivity)
        _ ≤ _ := by
          unfold bound
          field_simp
          linarith only [Qs (by linarith : 1 ≤ s)]
    | succ n ih =>
      apply step _ hs
      apply ih _ (by linarith)
      rw [Nat.cast_succ] at ht
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ i ∈ T, m i)*2)
  have ha := go n 2 le_rfl (by linarith [Qj (α:=ℝ) n])
  apply Qc _ at_two
  apply Qc _ (QC ha (Qa h2 (by norm_num : (0:ℝ)≤8)))
  unfold moment
  rw [QO,← ZB]
  apply Qt
  intro i _
  have h := Qa (initial _ (hz i)) (hm i)
  convert h using 1 <;> ring
end ZM

namespace ZM
open Finset Real

theorem point_lo (b y : ℝ) (h : 0 < b ∧ b < 1) :
    1/(1+y^2) ≤ (1-b)/((1-b)^2+y^2)+b/(b^2+y^2) := by
  have ur := h.1
  have hb1 := XB.mpr h.2
  rw [show 1/(1+y^2) = (1-b)/(1+y^2)+b/(1+y^2) by ring]
  exact QC (Q6 hb1.le (by positivity) (by nlinarith))
    (Q6 ur.le (by positivity) (by nlinarith))

theorem point_hi {a b : ℝ} (ha : 16 ≤ a) (h : 0 < b ∧ b < 1) (y : ℝ) :
    a/(a^2 + y^2) ≤ 21/20 * ((a+1/2-b)/((a+1/2-b)^2+y^2)+b/(b^2+y^2)) := by
  have hb := h.1
  have ht : 0 < a+1/2-b := by linarith [h.2]
  have bq : 0 < a := by linarith
  apply Qc _ (Qa
    (Qr (by positivity : 0 ≤ b/(b^2+y^2))) (by norm_num : (0:ℝ)≤21/20))
  rw [← Q1,div_le_div_iff₀ (by positivity) (by positivity)]
  have u : a+1/2-b ≤ 21/20*a := by linarith
  have v : a ≤ 21/20*(a+1/2-b) := by linarith [h.2]
  linarith only [Qb u (Qk bq.le ht.le),
    Qb v (Qx y)]

theorem log_pi2 : 17/10 ≤ log (2*π) := by
  have h := Z9 (show 0 < π/2 by positivity)
  have he : (π/2)⁻¹ ≤ 2/3 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [pi_gt_three]
  rw [Zr Xl (by norm_num)] at h
  rw [log_mul (by norm_num) Xl]
  linarith only [h,he,log_two_gt_d9]

theorem rearrange {a : ℝ} (ha : 16 ≤ a) :
    log a / 2 - log (2*π)/2 + 12/5/a + (1:ℝ)/40 ≤ log a/2 - 27/40 := by
  have h : 12/5/a ≤ 3/20 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith only [h,log_pi2]

noncomputable def root4 (t : ℝ) := exp (log |t|/4)

theorem fourth (y : ℝ) (hy : 0 < |y|) : root4 y ^ 8 = y^2 := by
  unfold root4
  rw [← Xn,show (↑(8:ℕ):ℝ)*(log |y|/4) = 2 * log |y| by norm_num;ring,
    two_mul,Real.exp_add,exp_log hy,← Xg,sq_abs]

theorem rational_kernel {s y : ℝ} (hs : 2 ≤ s) (hy : 0 < |y|) :
    (s^3 / (s^8 + root4 y ^ 8)) = (s^4 / ((s^4)^2+y^2)) / s := by
  have hp : 0 < s := by linarith
  rw [fourth y hy,← Wc]
  norm_num
  field_simp

theorem target_weight (y : ℝ) : exp (-(5/4)*Real.log |y|) = 1/(root4 y ^ 5) := by
  unfold root4
  rw [← Xn,one_div,← Real.exp_neg]
  congr 1
  norm_num
  ring
end ZM

namespace ZM
open Complex Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Finset
open scoped Topology

noncomputable def pair (u : ℝ) (p : vaF) : ℝ :=
  mult p * ((u-(p:ℂ).re)/((u-(p:ℂ).re)^2+(p:ℂ).im^2)
          + (p:ℂ).re/((p:ℂ).re^2+(p:ℂ).im^2))

theorem paired (u : ℝ) (hu : 1 ≤ u) :
    HasSum (pair u) ((deriv van (u:ℂ)/van (u:ℂ)).re +
      (2+Real.eulerMascheroniConstant-Real.log (4 * Real.pi))/2) := by
  have a1 : van 0 ≠ 0 := by rw [vcj]; norm_num
  have rh : van (u:ℂ) ≠ 0 := by
    intro h
    have h' := (Erdos985.Analytic.vbJ h).2
    simp only [ofReal_re] at h'
    exact h'.not_ge hu
  obtain ⟨-, b, H⟩ := vcM vbs a1 vek
  obtain ⟨-, e0⟩ := H 0 a1
  obtain ⟨ss, es⟩ := H (u:ℂ) rh
  have hz : ∀ ρ : vaF, (analyticOrderNatAt van ρ : ℂ) * (1 / (0 - (ρ : ℂ)) + 1 / ρ) = 0 := by
    intro ρ; simp
  simp only [hz, tsum_zero, add_zero, vfn, vcj, div_one] at e0
  have hb : b.re = -((2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2) := by
    have dn : completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1 := by
      rw [← completedRiemannZeta₀_one_sub]; norm_num
    have := vbX
    rw [← e0, dn, neg_re]
    rw [show (2 * completedRiemannZeta₀ 1).re = 2 * (completedRiemannZeta₀ 1).re by
      simp [mul_re]] at this
    linarith
  have f3 := Complex.reCLM.hasSum ss.hasSum
  simp only [Complex.reCLM_apply] at f3
  rw [es,add_re,hb,neg_add_eq_sub, ZR]
  refine f3.congr_fun λ p ↦ ?_
  simp only [pair, mult, mul_re,natCast_re,natCast_im,zero_mul,sub_zero,add_re,one_div,
    inv_re,normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,zero_sub]
  ring

theorem pair_nn {u : ℝ} (hu : 1 ≤ u) (p : vaF) : 0 ≤ pair u p := by
  obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.2
  have hp := vaJ p
  have ht : 0 < u-(p:ℂ).re := by linarith
  unfold pair
  positivity

theorem mass : HasSum (pair 1) (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) := by
  have h := paired 1 le_rfl
  rw [ofReal_one,vfo,div_one,vhM] at h
  have ht := vbX
  rw [show (2 * completedRiemannZeta₀ 1).re = 2 * (completedRiemannZeta₀ 1).re by
    simp [mul_re]] at ht
  convert h using 1
  linarith only [ht]

theorem primary (p : vaF) :
    mult p / (1+(p:ℂ).im^2) ≤ pair 1 p := by
  unfold pair
  rw [Xb]
  exact Qa (point_lo _ _ (Erdos985.Analytic.vbJ p.2)) (vaJ p)

theorem ordinate (p : vaF) : 19 < (p:ℂ).im^2 := by
  have h := mass.summable
  have he := h.le_tsum p (λ q _ ↦ pair_nn le_rfl q)
  rw [mass.tsum_eq] at he
  have ha := (primary p).trans_lt (he.trans_lt vfx)
  rw [div_lt_iff₀ (by positivity)] at ha
  linarith only [ha,one_le_mult p]

theorem far (p : vaF) : 2 ≤ |(p:ℂ).im| := by
  have h := ordinate p
  nlinarith only [h,sq_abs (p:ℂ).im, Z6 (p:ℂ).im]

theorem quadratic : HasSum (pair 1)
    (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) ∧
    Summable (λ p : vaF ↦ mult p / (p:ℂ).im^2) ∧
    (∑' p : vaF, mult p / (p:ℂ).im^2) ≤ 1/19 := by
  have major := mass.mul_left (20/19)
  have hp (p : vaF) : mult p / (p:ℂ).im^2 ≤ 20/19 * pair 1 p := by
    apply Qc _ (Qa (primary p) (by norm_num : (0:ℝ) ≤ 20/19))
    have h := ordinate p
    have hm := vaJ p
    rw [← Q1,div_le_div_iff₀ (by linarith) (by positivity)]
    linarith only [Qa h.le hm]
  have hq := QD (λ p ↦ QB (vaJ p) (Qx _)) hp major.summable
  refine ⟨mass,hq, (hq.tsum_le_tsum hp major.summable).trans ?_⟩
  rw [major.tsum_eq]
  linarith only [vfx]

theorem axis (S : Finset vaF) (s : ℝ) (hs : 2 ≤ s) :
    ∑ p ∈ S, mult p * (s^3/(s^8+root4 (p:ℂ).im ^ 8)) ≤
      21/20*(2*Real.log s - 27/40)/s := by
  have ha : 16 ≤ s^4 := by
    exact (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hs 4)
  have hu : 1 ≤ s^4+1/2 := by linarith
  have r3 : 0 < s := by linarith
  have sum := paired _ hu
  have c3 := sum.summable.sum_le_tsum S (λ p _ ↦ pair_nn hu p)
  rw [sum.tsum_eq] at c3
  have h1 : (∑ p ∈ S, pair (s^4+1/2) p) ≤ 2*Real.log s - 27/40 := by
    apply c3.trans
    have hr := rearrange ha
    rw [Qn] at hr
    norm_num only [Nat.cast_ofNat] at hr
    have hv := vig (show 2 ≤ s^4 by linarith)
    rw [Qn] at hv
    norm_num only [Nat.cast_ofNat] at hv
    linarith only [hv, vfx, hr]
  apply Qc _ (Qp
    (Qa h1 (by norm_num : (0:ℝ)≤21/20)) r3.le)
  rw [QO,Finset.sum_div]
  apply Qt
  intro p _
  rw [rational_kernel hs (by linarith only [far p]),← Q1]
  apply Qp _ r3.le
  unfold pair
  rw [mul_left_comm]
  exact Qa (point_hi ha (Erdos985.Analytic.vbJ p.2) _) (vaJ p)

theorem moment_bound (S : Finset vaF) :
    ∑ p ∈ S, mult p * Real.exp (-(5/4)*Real.log |(p:ℂ).im|) ≤ 5 := by
  let z (p : vaF) := root4 (p:ℂ).im
  have h2 : ∑ p ∈ S, mult p / z p ^ 8 ≤ 1/19 := by
    have h := quadratic.2
    apply Qc _ ((h.1.sum_le_tsum S (λ p _ ↦ QB (vaJ p) (Qx _))).trans h.2)
    exact Q8 (Zw rfl λ p _ ↦ by
      unfold z
      rw [fourth _ (by linarith only [far p])])
  apply Qc _ (sampled S mult z vaJ (λ _ ↦ QE _) h2 (axis S))
  apply Qt
  intro p _
  rw [target_weight]
  unfold z
  exact Q8 (by ring)
end ZM

namespace ZM
open Complex Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Finset
open scoped Topology

theorem match_zeta {z : ℂ} (hz : 2 ≤ |z.im|) :
    (riemannZeta z = 0 ↔ van z = 0) ∧
    analyticOrderNatAt riemannZeta z = analyticOrderNatAt van z := by
  have hi : z.im ≠ 0 := by intro h; rw [h,abs_zero] at hz; norm_num at hz
  have h0 : z ≠ 0 := λ h ↦ hi (by simp [h])
  have h1 : z ≠ 1 := λ h ↦ hi (by simp [h])
  have hg : Gammaℝ z ≠ 0 := by
    intro h
    obtain ⟨n,he⟩ := Gammaℝ_eq_zero_iff.mp h
    apply hi
    rw [he]
    simp
  let g : ℂ → ℂ := λ u ↦ (Gammaℝ u)⁻¹/(u*(u-1))
  have r7 : g z ≠ 0 := XQ (inv_ne_zero hg) (QL h0 (Qz.mpr h1))
  have ha : AnalyticAt ℂ g z := by
    have dc : AnalyticAt ℂ (λ u ↦ (Gammaℝ u)⁻¹) z :=
      differentiable_Gammaℝ_inv.differentiableOn.analyticOnNhd isOpen_univ z (ZN _)
    exact dc.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
      (QL h0 (Qz.mpr h1))
  have he : riemannZeta =ᶠ[𝓝 z] g * van := by
    filter_upwards [XY h0,XY h1] with u hu f0
    rw [Pi.mul_apply,vgV hu f0,riemannZeta_def_of_ne_zero hu]
    unfold g
    have h : u-1 ≠ 0 := Qz.mpr f0
    field_simp
  constructor
  · rw [he.self_of_nhds,Pi.mul_apply,mul_eq_zero,or_iff_right r7]
  · have m8 : AnalyticAt ℂ van z :=
      vbs.differentiableOn.analyticOnNhd isOpen_univ z (ZN _)
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr he,analyticOrderAt_mul ha m8,
      ha.analyticOrderAt_eq_zero.mpr r7, zero_add]
end ZM
namespace ZM
open Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Finset
open scoped Topology

theorem approx_fin {ι : Type} (f : ι → ℂ) : ∃ S : Finset ι,
    |(∑' p, f p).re| ≤ 1/10 + ∑ p ∈ S, ‖f p‖ := by
  by_cases hs : Summable f
  · obtain ⟨S,hS⟩ := (Metric.tendsto_nhds.mp hs.hasSum (1/10) (by norm_num)).exists
    rw [dist_comm,dist_eq_norm] at hS
    refine ⟨S,(Zz _).trans ?_⟩
    have h := Xq ((∑' p, f p) - (∑ p ∈ S, f p)) (∑ p ∈ S, f p)
    rw [ZR] at h
    exact h.trans (QC hS.le (XO _ _))
  · exact ⟨∅,by rw [tsum_eq_zero_of_not_summable hs]; norm_num⟩

theorem coeff (n : ℕ) (hn : 8 ≤ (n:ℝ)) (z : ℂ) (hy : 2 ≤ |z.im|) :
    ‖vcY n z‖ ≤ 3 / z.im^2 + Real.exp (Real.log n * z.re) / z.im^2 := by
  have b5 : 0 < (n:ℝ) := by linarith
  have r6 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact_mod_cast b5.ne')
  have hi : 0 < |z.im| := by linarith
  have so := hi.trans_le (Q0 z)
  have ha : |z.im| ≤ ‖2-z‖ := by simpa using Q0 (2-z)
  have hb : |z.im| ≤ ‖1+z‖ := by simpa using Q0 (1+z)
  have h0 := Qi.mp so
  have h2 := Qi.mp (hi.trans_le ha)
  have h1 := Qi.mp (hi.trans_le hb)
  have cx : 0 < z.im^2 := by rw [← sq_abs]; positivity
  have a0 {a b : ℂ} (h : |z.im| ≤ ‖a‖) (h' : |z.im| ≤ ‖b‖) :
      z.im^2 ≤ ‖a*b‖ := by
    rw [norm_mul,← sq_abs,Xg]
    exact Qw h h' hi.le (norm_nonneg _)
  have hc : vcY n z = 2 / (z*(2-z)) - (3/(n:ℂ)) / ((2-z)*(1+z)) -
      (n:ℂ)^z / (z*(1+z)) := by
    rw [vcY,Complex.cpow_neg_one,add_comm z 1]
    field_simp
    ring
  have hnz : ‖(n:ℂ)^z‖ = Real.exp (Real.log n * z.re) := by
    rw [Xw r6,Complex.norm_exp,← Complex.ofReal_natCast,
      ← Complex.ofReal_log b5.le,Complex.re_ofReal_mul]
  rw [hc]
  apply Qc (ZA _ _)
  apply QC
  · apply Qc (ZA _ _)
    rw [norm_div,norm_div,norm_div,Complex.norm_natCast]
    norm_num
    rw [← norm_mul,← norm_mul]
    have h3 : 3 / (n:ℝ) ≤ 1 := by rw [div_le_iff₀ b5]; linarith
    apply Qc (QC (Q6 (by norm_num : (0:ℝ) ≤ 2) cx
      (a0 (Q0 _) ha)) (div_le_div₀ (by norm_num) h3 cx (a0 ha hb)))
    exact Q8 (by ring)
  · rw [norm_div,hnz]
    exact Q6 (by positivity) cx (a0 (Q0 _) hb)

theorem scale_exp {t y b : ℝ} (ht : 0 < t) (hy : 0 < |y|) :
    t * Real.exp (Real.log t*b) / y^2 =
      t^2 * Real.exp (-(1-b)*Real.log t-2*Real.log |y|) := by
  rw [Real.exp_sub,two_mul,Real.exp_add,Zs hy,← Xg,sq_abs,
    show -(1-b)*Real.log t = Real.log t*b - Real.log t by ring,
    Real.exp_sub,Zs ht]
  field_simp

end ZM

namespace ZM
open Chebyshev Real Finset MeasureTheory
open scoped ArithmeticFunction

theorem part (n : ℕ) (t : ℝ) (hl : n ≤ t) (hu : t ≤ (n:ℝ)+1) :
    (∫ u in (0:ℝ)..t, Chebyshev.psi u) = (∫ u in (0:ℝ)..(n:ℝ), Chebyshev.psi u) +
      (t - n)*Chebyshev.psi n := by
  have h : (∫ u in (n:ℝ)..t, Chebyshev.psi u) =
           (∫ _ in (n:ℝ)..t, Chebyshev.psi n) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hl
    intro u f0
    have he : ⌊u⌋₊ = n := Wm (by linarith [f0.1] : 0 ≤ u) |>.mpr
      ⟨f0.1.le,f0.2.trans_le hu⟩
    rw [psi_eq_psi_coe_floor u,he]
  rw [QY,smul_eq_mul] at h
  rw [← h]
  exact (Z8 psi_mono.intervalIntegrable
    psi_mono.intervalIntegrable).symm

theorem integer_integral (n : ℕ) :
    (∫ u in (0:ℝ)..(n:ℝ), Chebyshev.psi u) =
    ∑ k ∈ range n, (Λ k : ℝ)*((n:ℝ)-k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,part n _ (by linarith) le_rfl,ih,add_sub_cancel_left,one_mul]
    have he : Chebyshev.psi n = ∑ k ∈ range (n+1), (Λ k : ℝ) := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast,show range (n+1) = Icc 0 n by ext; simp,
          ← add_sum_Ioc_eq_sum_Icc (Zk n)]
      simp
    rw [he,sum_range_succ,sum_range_succ,add_sub_cancel_left,mul_one,← add_assoc,← ZB]
    congr 1
    apply Zw rfl
    intros
    ring

theorem factor_integral (n : ℕ) (hn : 1 ≤ n) :
    (∫ u in (0:ℝ)..(n:ℝ), Chebyshev.psi u) =
    n * ∑ k ∈ range n, (Λ k : ℝ)*(1-(k:ℝ)/n) := by
  rw [integer_integral,QO]
  apply Zw rfl
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  intros
  field_simp

theorem numeric {n u psi E d W M : ℝ}
    (hn : 8 ≤ n) (hu : 0 ≤ u) (f0 : u ≤ 1)
    (hp : 0 ≤ psi) (gu : psi ≤ 6*n)
    (he : 1 - 3/(2*n) ≤ E) (he' : E ≤ 1)
    (hd : -0.6 ≤ d) (ty : d ≤ 0)
    (hw : |n*W| ≤ n*(1/10+3/19)+M) :
    |n*W+n*E-7*n/2+3-(n-1)*d+u*psi-u*n-u^2/2| ≤ 4*(n+u)+M := by
  have b5 : 0 < n := by linarith
  have he1 : n-3/2 ≤ n*E := by
    apply Qc _ (Qa he b5.le)
    exact Q8 (by field_simp)
  have ha := Qa he' b5.le
  have hb := Qa hd (by linarith : 0 ≤ n-1)
  have hc := Qa ty (by linarith : 0 ≤ n-1)
  have hu1 := Qb f0 b5.le
  have hu2 := Qa gu hu
  have hu3 := Qk hu hp
  have hu4 := pow_le_pow_left₀ hu f0 2
  obtain ⟨hwl, hwr⟩ := Xc.mp hw
  apply Xc.mpr
  constructor <;> linarith only [hn,hu,he1,ha,hb,hc,hu1,hu2,hu3,hu4,hwl,hwr,Qx u]

end ZM

namespace ZM
open Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Finset Chebyshev
open scoped ArithmeticFunction

noncomputable def weight (t : ℝ) (z : ℂ) : ℝ :=
  (analyticOrderNatAt riemannZeta z : ℝ) * Real.exp (-(1-z.re)*Real.log t - 2*Real.log |z.im|)

noncomputable def principal (n : ℕ) (p : vaF) : ℂ :=
  (analyticOrderNatAt van p : ℂ) * vcY n p

theorem single_weight (n : ℕ) (t : ℝ) (hn : 8 ≤ (n:ℝ)) (ht : (n:ℝ) ≤ t) (p : vaF) :
    n * ‖principal n p‖ ≤ 3*n * (mult p / (p:ℂ).im^2) + t^2 * weight t p := by
  have b5 : 0 < (n:ℝ) := by linarith
  have i4 := b5.trans_le ht
  have hm := vaJ p
  have hi : 0 < |(p:ℂ).im| := by linarith only [far p]
  have hr := (Erdos985.Analytic.vbJ p.2).1
  have a7 := Qq.mpr (Qb
    (Ql b5 ht) hr.le)
  have h := Qw ht a7 (QE _).le i4.le
  have hq := Qa (Qp h
    (Qx (p:ℂ).im)) hm
  rw [scale_exp (b := (p:ℂ).re) i4 hi] at hq
  unfold weight principal
  rw [norm_mul,Complex.norm_natCast,(match_zeta (far p)).2]
  apply Qc (Qa
    (Qa (coeff n hn p (far p)) hm) b5.le)
  change (n:ℝ) * (mult p * _) ≤ _ + t^2 * (mult p * _)
  linear_combination hq

theorem zeros (n : ℕ) (t : ℝ) (hn : 8 ≤ (n:ℝ)) (ht : (n:ℝ) ≤ t) :
    ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 2 ≤ |z.im|) ∧
    |(n:ℝ)*(∑' p, principal n p).re| ≤
      n*(1/10+3/19) + t^2 * ∑ z ∈ S, weight t z := by
  obtain ⟨S,hS⟩ := approx_fin (principal n)
  let e : vaF ↪ ℂ := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨S.map e,?_,?_⟩
  · intro z hz
    obtain ⟨p,_,rfl⟩ := mem_map.mp hz
    exact ⟨(match_zeta (far p)).1.mpr p.2,far p⟩
  · rw [abs_mul,Q4 (Qj n),sum_map]
    apply Qc (Qa hS (Qj n))
    have h2 := quadratic.2
    have hq := (h2.1.sum_le_tsum S (λ p _ ↦ QB (vaJ p) (Qx _))).trans h2.2
    have hw := Qt (s:=S) (λ p _ ↦ single_weight n t hn ht p)
    rw [ZB,← QO,← QO,← QO] at hw
    change _ ≤ _ + t^2 * ∑ p ∈ S, weight t p
    linarith only [hw,Qa hq (Qj n)]

theorem explicit_majorant : SmoothedInterval.H1 := by
  intro t ht
  let n := ⌊t⌋₊
  have zp : (8:ℝ) ≤ t := by
    exact ((by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) (by decide : 3 ≤ 626))).trans ht
  have r6 : 8 ≤ n := Nat.le_floor (by norm_num;exact zp)
  have hn : 8 ≤ (n:ℝ) := by exact_mod_cast r6
  have hx : 1 ≤ n := by omega
  have b5 : 0 < (n:ℝ) := by linarith
  have hl : (n:ℝ) ≤ t := ZO (by linarith only [zp])
  have hu : t ≤ (n:ℝ)+1 := (Zl _).le
  obtain ⟨S,hS,hW⟩ := zeros n t hn hl
  refine ⟨S,hS,?_⟩
  have hE := (veM n hx).2
  have hd := vdX.2
  have gu : Chebyshev.psi n ≤ 6*(n:ℝ) := by
    apply Qc (psi_le_const_mul_self b5.le)
    apply Qb _ b5.le
    rw [show (4:ℝ)=2*2 by norm_num,Qu (by norm_num) (by norm_num)]
    linarith only [Zd]
  have h := numeric hn (show 0 ≤ t-n by linarith) (by linarith)
    (psi_nonneg _) gu hE.1 hE.2 hd.1 hd.2 hW
  rw [add_sub_cancel] at h
  have f3 := congrArg Complex.re (vgr n hx)
  have e1 : (1 - 1 / (n : ℂ)) = ((1 - 1 / n : ℝ) : ℂ) := by push_cast; rfl
  have e2 : ((n : ℂ) / 2 + (Real.log n : ℂ) - 7 / 2 + 3 / (n : ℂ))
      = (((n : ℝ) / 2 + Real.log n - 7 / 2 + 3 / n : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2] at f3
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at f3
  rw [part n t hl hu, factor_integral n hx, f3]
  apply Qc _ h
  apply Q8
  congr 1
  unfold principal
  field_simp
  ring

end ZM
namespace Shifted
noncomputable section
def kernel (s β T : ℝ) : ℝ :=
  (s - β) / ((s - β)^2 + T^2) + (s - 1 + β) / ((s - 1 + β)^2 + T^2)

def u (s β : ℝ) := s*(s-1)+β*(1-β)

theorem positive {s β : ℝ} (hs : 1 < s) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    0 < u s β := by
  unfold u
  exact add_pos_of_pos_of_nonneg (XD (by linarith) (by linarith))
    (Qk h0 (by linarith))

theorem kernel_eq {s β : ℝ} (hs : 1 < s) (h0 : 0 ≤ β) (h1 : β ≤ 1) (T : ℝ) :
    kernel s β T =
      (2*s-1)*((u s β + T^2)/((u s β + T^2)^2 + (2*β-1)^2*T^2)) := by
  have h : 0 < s - β := by linarith
  have h' : 0 < s - 1 + β := by linarith
  have e : (u s β + T^2)^2 + (2*β-1)^2*T^2 =
      ((s-β)^2 + T^2)*((s-1+β)^2+T^2) := by unfold u; ring
  rw [e]
  unfold kernel
  field_simp
  unfold u
  ring

theorem order_ratio {x y c t : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (ni : 1 ≤ y) (hc : 0 ≤ c) (uh : c ≤ 1) (ht : 0 ≤ t) :
    (y+t)/((y+t)^2 + c*t) ≤ (x+t)/((x+t)^2+c*t) := by
  have h : 0 < y := hx.trans_le hy
  have hk : c*t ≤ (x+t)*(y+t) := by
    have hct : c*t ≤ t := XL ht uh
    exact hct.trans ((show t ≤ x+t by linarith).trans
      (ZL (by positivity) (by linarith)))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Qk (QX.mpr hy) (QX.mpr hk)]

/-- A criterion for differencing the contributions of two reflected zeros.
The separation of the second abscissa has no upper bound here except via k. -/
theorem kernel_pair {s b k β : ℝ} (hs : 1 < s) (hb : s ≤ b)
    (nu : 1 ≤ b*(b-1)) (hk : k*(2*b-1) ≤ 2*s-1)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (T : ℝ) :
    k * kernel b β T ≤ kernel s β T := by
  have bp := hs.trans_le hb
  rw [kernel_eq bp h0 h1, kernel_eq hs h0 h1, ← mul_assoc]
  have hu := positive bp h0 h1
  have nl : u s β ≤ u b β := by
    unfold u
    linarith only [Qk (QX.mpr hb) (show 0 ≤ b+s-1 by linarith)]
  have f0 : 1 ≤ u b β :=
    nu.trans (Qr (Qk h0 (by linarith)))
  have hh : (2*β-1)^2 ≤ 1 := by nlinarith
  exact Qw hk (order_ratio (positive hs h0 h1) nl f0 (Qx _) hh (Qx T))
    (by positivity) (by linarith)

theorem isolate {s b k β : ℝ} (hs : 1 < s) (hb : s ≤ b)
    (hk : 0 ≤ k) (hj : k*(2*b-1)*s ≤ b*(b-1))
    (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    1/(s-β) + k * kernel b β 0 ≤ kernel s β 0 := by
  have hp := hs.trans_le hb
  have ur := positive hp h0 h1
  have hx : 0 < s-β := by linarith
  have hy : 0 < s-1+β := by linarith
  have eq : kernel b β 0 = (2*b-1)/u b β := by
    rw [kernel_eq hp h0 h1]
    ring_nf
    field_simp
    <;> ring
  have eq' : kernel s β 0 = 1/(s-β) + 1/(s-1+β) := by
    unfold kernel
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
    field_simp
  rw [eq, eq', add_le_add_iff_left, ← Q1, div_le_div_iff₀ ur hy, one_mul]
  exact (Qa (by linarith : s-1+β ≤ s)
    (Qk         hk (by linarith))).trans (hj.trans
      (Qr (Qk h0 (by linarith))))

theorem numerical {r β : ℝ} (hr : 0 < r) (hr' : r ≤ 13/120)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    let s := 1+r
    let b := 1.619+0.93*r
    (∀ T, 0.4465 * kernel b β T ≤ kernel s β T) ∧
    1/(s-β) + 0.4465 * kernel b β 0 ≤ kernel s β 0 := by
  intro s b
  have hs : 1 < s := by unfold s; linarith
  have hb : s ≤ b := by unfold s b; linarith
  have nu : 1 ≤ b*(b-1) := by unfold b; nlinarith
  have hj : 0.4465*(2*b-1)*s ≤ b*(b-1) := by unfold s b; nlinarith
  have hk : 0.4465*(2*b-1) ≤ 2*s-1 := by unfold s b; linarith
  exact ⟨kernel_pair hs hb nu hk h0 h1, isolate hs hb (by norm_num) hj h0 h1⟩

theorem poly (x : ℝ) :
    0 ≤ 11.01814792+18.798816*x+11.5352*(2*x^2-1)+
      4.72*(4*x^3-3*x)+(8*x^4-8*x^2+1) := by
  have h : 0 ≤ 8*((x+0.91)*(x+0.27))^2 := by positivity
  linarith only [h]

theorem finish {Q β : ℝ} (hQ : 30 ≤ Q) (hb : β < 1)
    (h : 18.798816/(1+3.25/Q-β) ≤ 11.01814792/(3.25/Q) + 9.977948928*(Q/9.67)) :
    1 ≤ (1-β)*Q := by
  have hq : 0 < Q := by linarith
  by_contra! he
  have hx : 0 < 1 + 3.25/Q - β := by
    linarith only [hb, show 0 < 3.25/Q by positivity]
  have h1 : 1 + 3.25/Q - β < 4.25/Q := by
    field_simp
    linarith
  have hl := Qf (div_lt_div_of_pos_left (by norm_num) hx h1) h
  field_simp at hl
  <;> linarith
end
end Shifted

namespace Six
def D : Nat := 10^14
def step (n : Nat) : Nat := n^2 / D
def liftPow (a : Nat) : Nat → Nat
  | 0 => a
  | i+1 => step (liftPow a i)

def lower (p q : Nat) : Nat := liftPow (D+D*p/(q*65536)) 16
def scale (a w s : Nat) : Nat := (D*w*a*s)/(a^2*D+s)
def cost (s : Nat) : Nat :=
  scale 2500 300 s + scale 10000 400 s + scale 40000 200 s +
  scale 200000 110 s + scale 2000000 20 s + scale 50000000 4 s
def q (i : Nat) : Nat := max 300000 (967*(i+1-232))
def row (i : Nat) : Bool :=
  decide (430^2 * 10000 * D^2 ≤ cost (lower (2*i) 100) * lower 4300000 (q i))
def block (i : Nat) : Nat → Bool
 | 0 => true
 | n+1 => row (i+n) && block i n

set_option maxRecDepth 6000 in
theorem checked : block 540 1860 = true := by decide +kernel

theorem using_block (i k j : Nat) (h : block i k = true) (l : i ≤ j) (r : j < i+k) :
    row j = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [block, Bool.and_eq_true] at h
    by_cases he : j = i+k
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem certified (i : Nat) (hl : 540 ≤ i) (hu : i < 2400) :
     430^2 * 10000 * D^2 ≤ cost (lower (2*i) 100) * lower 4300000 (q i) :=
  of_decide_eq_true (using_block 540 1860 i checked hl hu)

end Six

namespace Six
open Real

theorem Dpos : (0:ℝ) < D := by norm_num [D]

theorem iter_est {a : ℕ} {z : ℝ} (ha : (a:ℝ) ≤ D * exp z) (k : ℕ) :
    (liftPow a k : ℝ) ≤ D * exp (2^k*z) := by
  have hd := Dpos
  induction k with
  | zero => simpa [liftPow] using ha
  | succ k ih =>
    rw [liftPow,step]
    apply Qc Xt
    rw [Nat.cast_pow, div_le_iff₀ hd]
    apply Qc (pow_le_pow_left₀ (Qj _) ih 2)
    rw [show (2:ℝ)^(k+1)*z = 2^k*z+2^k*z by ring, exp_add]
    exact Q8 (by ring)

theorem lower_exp (p b : ℕ) (hb : 0 < b) :
    (lower p b : ℝ) ≤ D * exp (p/(b:ℝ)) := by
  have hd := Dpos
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  let z := (p:ℝ)/(b*65536)
  have base : ((D+D*p/(b*65536):ℕ):ℝ) ≤ D * exp z := by
    rw [Nat.cast_add]
    apply Qc (Wk (Xt (m:=D*p) (n:=b*65536)) (D:ℝ))
    apply Qc _ (Qa (QN z) hd.le)
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    unfold z
    exact Q8 (by ring)
  unfold lower
  have h := iter_est base 16
  rw [show (2:ℝ)^16*z = p/(b:ℝ) by unfold z; field_simp; ring] at h
  exact h

noncomputable def value (a w : ℕ) (y : ℝ) : ℝ := w * (a:ℝ) * y / ((a:ℝ)^2 + y)
noncomputable def total (y : ℝ) : ℝ :=
  value 2500 300 y + value 10000 400 y + value 40000 200 y +
  value 200000 110 y + value 2000000 20 y + value 50000000 4 y

theorem scale_est {y : ℝ} {s : ℕ} (hs : (s:ℝ) ≤ D*y) (hy : 0 < y)
    (a w : ℕ) (ha : 0 < a) : (scale a w s : ℝ) ≤ D*value a w y := by
  have hd := Dpos
  have bq : (0:ℝ) < a := by exact_mod_cast ha
  unfold scale value
  apply Qc Xt
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  rw [← Q1,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Qa hs
    (show 0 ≤ (D:ℝ)*w*(a:ℝ)^3 by positivity)]

theorem cost_est {y : ℝ} {s : ℕ} (hs : (s:ℝ) ≤ D*y) (hy : 0 < y) :
    (cost s : ℝ) ≤ D*total y := by
  unfold cost total
  simp only [Nat.cast_add, mul_add]
  exact QC (QC (QC (QC (QC
    (scale_est hs hy 2500 300 (by decide)) (scale_est hs hy 10000 400 (by decide)))
    (scale_est hs hy 40000 200 (by decide))) (scale_est hs hy 200000 110 (by decide)))
    (scale_est hs hy 2000000 20 (by decide))) (scale_est hs hy 50000000 4 (by decide))

noncomputable def Q (u : ℝ) : ℝ := max 30 (9.67*(u-2.32))

theorem q_est {i : ℕ} {u : ℝ} (hi : 540 ≤ i) (hx : 100*u < (i:ℝ)+1) :
    10000*Q u ≤ (q i:ℝ) := by
  have hn : 232 ≤ i+1 := by omega
  have h₁ : (300000:ℝ) ≤ (q i:ℝ) := by
    exact_mod_cast (show 300000 ≤ q i from Qh _ _)
  have h₂ : ((967*(i+1-232):ℕ):ℝ) ≤ (q i:ℝ) := by
    exact_mod_cast (show 967*(i+1-232) ≤ q i from Qo _ _)
  rw [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_add] at h₂
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h₂
  unfold Q
  rcases Zn (9.67*(u-2.32)) 30 with h|h
  · rw [Zx h]; linarith only [h₁]
  · rw [ZK h]; linarith only [h₂,hx]

set_option maxRecDepth 6000 in
theorem majorant {u : ℝ} (hu : 5.4 ≤ u) (f0 : u < 24) :
    430^2 * exp (-(430/Q u)) ≤ total (exp (2*u))/10000 := by
  let i := ⌊100*u⌋₊
  have hi : 540 ≤ i := Nat.le_floor (by norm_num; linarith)
  have hj : i < 2400 := (Nat.floor_lt (by linarith : 0 ≤ 100*u)).mpr (by norm_num; linarith)
  have hl : (i:ℝ) ≤ 100*u := ZO (by linarith)
  have hr : 100*u < (i:ℝ)+1 := Zl _
  have hq : 0 < Q u := Qf (by norm_num : (0:ℝ)<30) (Qh _ _)
  have hd := Dpos
  have zq : 0 < q i := Qf (by decide : 0 < 300000) (Qh _ _)
  have hs : (lower (2*i) 100 : ℝ) ≤ D * exp (2*u) := by
    apply Qc (lower_exp (2*i) 100 (by decide))
    apply Qa _ hd.le
    apply Qq.mpr
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hl]
  have he : (lower 4300000 (q i) : ℝ) ≤ D * exp (430/Q u) := by
    apply Qc (lower_exp _ _ zq)
    apply Qa _ hd.le
    apply Qq.mpr
    rw [div_le_div_iff₀ (show (0:ℝ)<q i by exact_mod_cast zq) hq]
    norm_num only [Nat.cast_ofNat]
    linarith only [q_est hi hr]
  have cert : (430:ℝ)^2 * 10000 * (D:ℝ)^2 ≤
      (cost (lower (2*i) 100):ℝ) * (lower 4300000 (q i):ℝ) := by
    exact_mod_cast certified i hi hj
  have hc := cost_est hs (QE _)
  have h := cert.trans (Qw hc he (Qj _)
    ((Qj _).trans hc))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (QE _) (by norm_num)]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
  linarith only [h]

end Six

namespace Six
open Real
theorem attenuate {a L d : ℝ} (ha : 0 < a) (hl : a ≤ L) (hc : 2 ≤ d*a) :
    L^2 * exp (-(d*L)) ≤ a^2 * exp (-(d*a)) := by
  have hs : L ≤ a*exp ((d*(L-a))/2) := by
    apply Qc _ (Qa (QN _) ha.le)
    linarith only [Qb hc (QX.mpr hl)]
  have h := Qb (pow_le_pow_left₀ (ha.le.trans hl) hs 2)
    (QE (-(d*L))).le
  rw [mul_pow, sq (exp _), mul_assoc, ← exp_add, ← exp_add,
    show d*(L-a)/2 + d*(L-a)/2 + -(d*L) = -(d*a) by ring] at h
  exact h

theorem exp_lb (n : ℕ) : (2.718:ℝ)^n ≤ exp n := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (show (2.718:ℝ) ≤ exp 1 by linarith [XV]) n
  rw [← exp_nat_mul,mul_one] at h
  exact h

theorem small {L d : ℝ} (hl : 430 ≤ L) (hd : 1/30 ≤ d) :
    L^2 * exp (-(d*L)) ≤ 0.13 := by
  apply (attenuate (by norm_num) hl (by linarith)).trans
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (QE _)]
  have h : (2.718:ℝ)^14 * (4/3) ≤ exp (d*430) := by
    have he : (4/3:ℝ) ≤ exp (1/3) := by linarith [QN (1/3)]
    apply Qc (Qw (exp_lb 14) he (by norm_num) (by positivity))
    rw [← exp_add,Qq]
    norm_num
    linarith
  apply Qc _ (Qa h (by norm_num : (0:ℝ)≤0.13))
  norm_num

theorem large {L d u : ℝ} (hl : 430 ≤ L) (hu : 24 ≤ u)
    (hd : 1 ≤ d*Q u) : L^2 * exp (-(d*L)-2*u) ≤ 0.001*exp (-(5/4)*u) := by
  have i2 : 0 < u := by linarith
  have hq : 0 < Q u := Qf (by norm_num : (0:ℝ)<30) (Qh _ _)
  have zy : 0 < d := by
    by_contra! h
    linarith only [hd,mul_nonpos_of_nonpos_of_nonneg h hq.le]
  have zs : Q u ≤ 10*u := max_le (by linarith) (by linarith)
  have h1 : L ≤ (10*u)*exp (d*L/2) := by
    have h : d*L ≤ exp (d*L/2) := by
      rw [show d*L/2 = (d*L/2-1)+1 by ring, exp_add]
      apply Qc _ (Qw (show d*L/2 ≤ exp (d*L/2-1) by
        linarith only [QN (d*L/2-1)]) (show 2 ≤ exp 1 by
        linarith [XV]) (by norm_num) (by positivity))
      linarith
    apply Qc _ (Qa h (show 0 ≤ 10*u by positivity))
    linarith only [Qb
      (hd.trans (Qa zs zy.le)) (show 0 ≤ L by linarith)]
  have h2 : (10*u)^2*exp (-(3/4*u)) ≤ 0.001 := by
    have he := attenuate (by norm_num) hu (d:=3/4) (by norm_num)
    have hm : (24:ℝ)^2*exp (-(3/4*24)) ≤ 0.00001 := by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (QE _)]
      rw [show (3/4*24:ℝ) = (18:ℕ) by norm_num]
      apply Qc _ (Qa (exp_lb 18) (by norm_num))
      norm_num
    linarith only [he,hm]
  have h3 := pow_le_pow_left₀ (show 0 ≤ L by linarith) h1 2
  apply Qc (Qb h3 (QE _).le)
  apply Qc _ (Qb h2 (QE _).le)
  rw [mul_pow,sq (exp _),mul_assoc,← exp_add,← exp_add,
    show d*L/2+d*L/2+(-(d*L)-2*u)= -(3/4*u)+(-(5/4)*u) by ring,exp_add,mul_assoc]

theorem medium {L d u : ℝ} (hl : 430 ≤ L) (hu : 5.4 ≤ u) (f0 : u < 24)
    (hd : 1 ≤ d*Q u) :
    L^2*exp (-(d*L)) ≤ total (exp (2*u))/10000 := by
  have hq : 0 < Q u := Qf (by norm_num : (0:ℝ)<30) (Qh _ _)
  have zs : Q u ≤ 215 := max_le (by norm_num) (by linarith)
  have ty : 1/Q u ≤ d := (div_le_iff₀ hq).mpr hd
  have hs : 2 ≤ (1/Q u)*430 := by
    rw [XZ, le_div_iff₀ hq]; linarith
  apply Qc _ (majorant hu f0)
  apply Qc (Qa
    (Qq.mpr (neg_le_neg (Qb ty (by linarith : 0 ≤ L))))
    (Qx L))
  simpa only [XZ,one_mul] using attenuate (by norm_num) hl hs

end Six

namespace Six
open Real Finset ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld

noncomputable def reflect : vaF ↪ vaF := {
  toFun := λ p ↦ ⟨1-p.val, (vip p.val).trans p.property⟩
  inj' := by
    intro p q h
    have hh : 1-p.val = 1-q.val := congrArg (λ x : vaF ↦ x.val) h
    exact Subtype.ext (by linear_combination -hh)
}

theorem mult_reflect (p : vaF) : mult (reflect p) = mult p := by
  let g : ℂ → ℂ := λ z ↦ 1-z
  have h : van ∘ g = van := funext vip
  have hg : AnalyticAt ℂ g p.val := analyticAt_const.sub analyticAt_id
  have hg' : deriv g p.val ≠ 0 := by
    have ha : HasDerivAt g (-1) p.val := (hasDerivAt_id' p.val).const_sub 1
    rw [ha.deriv]; norm_num
  have he : analyticOrderAt (van ∘ g) p.val = analyticOrderAt van (g p.val) :=
    analyticOrderAt_comp_of_deriv_ne_zero hg hg'
  rw [h] at he
  change (analyticOrderNatAt van (g p.val):ℝ) = analyticOrderNatAt van p.val
  unfold analyticOrderNatAt
  rw [he]

noncomputable def k (a : ℝ) (p : vaF) := mult p * (a/(a^2 + p.val.im^2))

theorem k_reflect (a : ℝ) (p : vaF) : k a (reflect p) = k a p := by
  unfold k
  rw [mult_reflect]
  change mult p * (a/(a^2+(1-p.val).im^2)) = _
  simp [Complex.sub_im]

theorem whole (S : Finset vaF) {a b : ℝ} (ha : 2500 ≤ a) (hb : a ≤ exp b) :
    ∑ p ∈ S, k a p ≤ 21/20*((b-17/10)/2 + 0.026) := by
  have hh : 1 ≤ a+1/2 := by linarith
  have hf := paired _ hh
  have hs := hf.summable.sum_le_tsum S (λ p _ ↦ pair_nn hh p)
  rw [hf.tsum_eq] at hs
  have cy : ∑ p ∈ S, pair (a+1/2) p ≤ (b-17/10)/2 + 0.026 := by
    apply hs.trans
    have b2 := Z2 (show 0 < a by linarith) |>.mpr hb
    have a2 : 12/5/a ≤ 0.001 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith only [vig (show 2 ≤ a by linarith),vfx,ZM.log_pi2,b2,a2]
  apply Qc _ (Qa cy (by norm_num : (0:ℝ) ≤ 21/20))
  rw [QO]
  apply Qt
  intro p _
  unfold k pair
  rw [mul_left_comm (21/20:ℝ)]
  exact Qa
    (point_hi (by linarith) (Erdos985.Analytic.vbJ p.property) p.val.im) (vaJ p)

theorem half (S : Finset vaF) (hr : ∀ p ∈ S, 1/2 < p.val.re)
    {a b : ℝ} (ha : 2500 ≤ a) (hb : a ≤ exp b) :
    ∑ p ∈ S, k a p ≤ 21/40*((b-17/10)/2 + 0.026) := by
  classical
  have hd : Disjoint S (S.map reflect) := by
    rw [disjoint_left]
    intro p hp hi
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hi
    have h : 1/2 < (1-q.val).re := hr (reflect q) hp
    rw [Complex.sub_re,Complex.one_re] at h
    linarith only [h,hr q hq]
  have hw := whole (S ∪ S.map reflect) ha hb
  rw [sum_union hd,sum_map] at hw
  simp only [k_reflect] at hw
  linarith only [hw]

theorem sample_log {a b : ℝ} (n : ℕ) (hn : 0 ≤ b-n+1) (ha : a ≤ (2.718:ℝ)^n*(b-n+1)) :
    a ≤ exp b := by
  apply ha.trans
  apply Qc (Qw (exp_lb n) (QN _) hn (by positivity))
  rw [← exp_add]
  exact Qq.mpr (by linarith)

noncomputable def sampledCost (p : vaF) : ℝ :=
  (300*k 2500 p + 400*k 10000 p + 200*k 40000 p + 110*k 200000 p +
    20*k 2000000 p + 4*k 50000000 p)/10000

theorem all_six (S : Finset vaF) (h : ∀ p ∈ S, 1/2 < p.val.re) :
    ∑ p ∈ S, sampledCost p ≤ 0.222 := by
  have h1 := half S h (a:=2500) (b:=8) le_rfl (sample_log 8 (by norm_num) (by norm_num))
  have h2 := half S h (a:=10000) (b:=9.5) (by norm_num) (sample_log 9 (by norm_num) (by norm_num))
  have h3 := half S h (a:=40000) (b:=11) (by norm_num) (sample_log 11 (by norm_num) (by norm_num))
  have h4 := half S h (a:=200000) (b:=12.5) (by norm_num) (sample_log 12 (by norm_num) (by norm_num))
  have h5 := half S h (a:=2000000) (b:=15) (by norm_num) (sample_log 15 (by norm_num) (by norm_num))
  have h6 := half S h (a:=50000000) (b:=18) (by norm_num) (sample_log 18 (by norm_num) (by norm_num))
  unfold sampledCost
  rw [← sum_div]
  simp only [ZB,← QO]
  linarith only [h1,h2,h3,h4,h5,h6]

theorem sample_value (p : vaF) :
    sampledCost p = mult p * (total (p.val.im^2)/10000 / p.val.im^2) := by
  have h := ordinate p
  have hy : p.val.im ≠ 0 := by intro he; rw [he] at h; norm_num at h
  have hs (a w : ℕ) : mult p * value a w (p.val.im^2) / p.val.im^2 =
      w * k a p := by
    unfold k value
    rw [← Q1,div_right_comm]
    field_simp
  unfold sampledCost total
  rw [← Q1,← Q1,div_right_comm _ 10000]
  simp only [mul_add,add_div,hs,Nat.cast_ofNat]
end Six

namespace Six
open Real

theorem log3hi : log 3 ≤ 1.1 := by
  have h : (1.025:ℝ)^4 ≤ exp 0.1 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.025)
      (show (1.025:ℝ) ≤ exp 0.025 by linarith [QN 0.025]) 4
    rw [← Xn] at hh
    norm_num at hh ⊢
    exact hh
  apply (Z2 (by norm_num : (0:ℝ)<3)).mpr
  rw [show (1.1:ℝ)=1+0.1 by norm_num,exp_add]
  apply Qc _ (Qw (show (2.718:ℝ) ≤ exp 1 by linarith [XV]) h
    (by norm_num) (by positivity))
  norm_num

theorem shifted_log {T : ℝ} (ht : 4 ≤ T) :
    log T-2.39+8/T ≤ Q (log T)/9.67 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<9.67)).mpr
  have i4 : 0 < T := by linarith
  have h2 : log 2 ≤ 0.7 := by linarith [Zd]
  have hq : 30 ≤ Q (log T) := Qh _ _
  rcases Zn T 16 with h|h
  · have hb := Ql i4 (show T ≤ (2:ℝ)^4 by norm_num; exact h)
    rw [Qn] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have he : 8/T ≤ 2 := (div_le_iff₀ i4).mpr (by linarith)
    linarith only [hb,hq,h2,he]
  rcases Zn T 128 with h'|h'
  · have hb := Ql i4 (show T ≤ (2:ℝ)^7 by norm_num; exact h')
    rw [Qn] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have he : 8/T ≤ 0.5 := (div_le_iff₀ i4).mpr (by linarith)
    linarith only [hb,hq,h2,he]
  · have hh : 9.67 * (log T - 2.32) ≤ Q (log T) := Qo _ _
    have he : 8/T ≤ 1/16 := (div_le_iff₀ i4).mpr (by linarith)
    linarith only [he,hh]

noncomputable def cap (Y : ℝ) := (1-0.4465)/2*(log Y-1.83)+3/Y

/-- The four positive-frequency estimates can be supplied separately.
The pole at the first frequency is the only retained zero. -/
theorem region_of_estimates {T β a b c d e : ℝ} (ht : 4 ≤ T) (hb : β < 1)
    (ha : a ≤ 1/(3.25/Q (log T))-0.88)
    (h1 : b ≤ cap T-1/(1+3.25/Q (log T)-β))
    (h2 : c ≤ cap (2*T)) (h3 : d ≤ cap (3*T)) (h4 : e ≤ cap (4*T))
    (h0 : 0 ≤ 11.01814792*a+18.798816*b+11.5352*c+4.72*d+e) :
    1 ≤ (1-β)*Q (log T) := by
  have hq : 30 ≤ Q (log T) := Qh _ _
  have i4 : 0 < T := by linarith
  have zt : log 2 ≤ 0.7 := by linarith [Zd]
  have hl4 : log 4 ≤ 1.4 := by
    rw [show (4:ℝ)=2*2 by norm_num, Qu (by norm_num) (by norm_num)]
    linarith only [zt]
  unfold cap at h1 h2 h3 h4
  rw [Qu (by norm_num) i4.ne',← div_div] at h2 h3 h4
  apply Shifted.finish hq hb
  have hp : 0 < 1/T := by positivity
  have he := shifted_log ht
  simp only [div_eq_mul_inv, one_mul] at h1 h2 h3 h4 ha hp he ⊢
  linarith only [ha,h0,h1,h2,h3,h4,zt,log3hi,hl4,hp,he]

end Six

namespace Six
open Real Finset ZM Erdos985.Analytic Schoenfeld
open SmoothedInterval

def Region : Prop :=
  ∀ z : ℂ, riemannZeta z = 0 → 2 ≤ |z.im| → 1 ≤ (1-z.re)*Q (log |z.im|)

noncomputable def massTerm (L : ℝ) (p : vaF) :=
  mult p * exp (-(1-p.val.re)*L - 2*log |p.val.im|)

theorem each {L : ℝ} (hl : 430 ≤ L) (p : vaF)
    (hr : 1 ≤ (1-p.val.re)*Q (log |p.val.im|)) :
    L^2 * massTerm L p ≤ 0.13*(mult p / p.val.im^2) +
      0.001 * (mult p * exp (-(5/4)*log |p.val.im|)) +
      (if 1/2 < p.val.re then sampledCost p else 0) := by
  let u := log |p.val.im|
  let d := 1-p.val.re
  have hm := vaJ p
  have hy : 0 < |p.val.im| := by linarith only [far p]
  have hk : 0 ≤ sampledCost p := by unfold sampledCost k; positivity
  have hi : 0 ≤ (if 1/2 < p.val.re then sampledCost p else 0) := by split <;> positivity
  have eq : L^2 * massTerm L p = (L^2 * exp (-(d*L))) * (mult p / p.val.im^2) := by
    unfold massTerm d
    rw [exp_sub,two_mul,exp_add,exp_log hy,← Xg,sq_abs,Wd]
    ring
  by_cases hb : 1/30 ≤ d
  · rw [eq]
    apply Qc (Qb (small hl hb) (by positivity))
    exact Qc (Qr (by positivity)) (Qr hi)
  have hβ : 1/2 < p.val.re := by unfold d at hb; linarith
  have hu : 5.4 ≤ u := by
    by_contra! f0
    have hq : Q u = 30 := Zx (by linarith)
    change 1 ≤ d * Q u at hr
    rw [hq] at hr
    linarith
  by_cases ht : u < 24
  · rw [eq,if_pos hβ]
    apply Qc _ (QR (by positivity))
    rw [sample_value]
    have h := medium hl hu ht hr
    unfold u at h
    rw [two_mul,exp_add,exp_log hy,← Xg,sq_abs] at h
    apply Qc (Qb h (by positivity))
    exact Q8 (by ring)
  · have h := large hl (XF ht) hr
    apply Qc _ (Qr hi)
    apply Qc _ (QR (by positivity))
    unfold massTerm
    rw [Wd (1-p.val.re)]
    linarith only [Qa h hm]

theorem aggregate (region : Region) {L : ℝ} (hl : 430 ≤ L) (S : Finset vaF) :
    L^2 * ∑ p ∈ S, massTerm L p ≤ 0.239 := by
  have hh := quadratic.2
  have hq := (hh.1.sum_le_tsum S (λ p _ ↦ QB (vaJ p) (Qx _))).trans hh.2
  have hi := moment_bound S
  have hs := all_six (S.filter (λ p ↦ 1/2 < p.val.re))
    (λ _ h ↦ (QA.mp h).2)
  rw [sum_filter] at hs
  have ht (p : vaF) : 1 ≤ (1-p.val.re)*Q (log |p.val.im|) :=
    region p ((match_zeta (far p)).1.mpr p.property) (far p)
  have hf := Qt (s:=S) (λ p _ ↦ each hl p (ht p))
  simp only [ZB, ← QO] at hf
  linarith only [hf,hq,hi,hs]

theorem result (region : Region) (t : ℝ) (hx : (2:ℝ)^626 ≤ t) :
    |(∫ u in (0:ℝ)..t, Chebyshev.psi u) - t^2/2| ≤
      6/25*(t/log t)^2 := by
  have ht : 0 < t := Qf (by positivity) hx
  have hl : 430 ≤ log t := by
    have h := Ql (by positivity) hx
    rw [Qn] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Z7]
  obtain ⟨S,hS,he⟩ := explicit_majorant t hx
  let e : ↥S ↪ vaF := {
    toFun := λ p ↦ ⟨p.val,(match_zeta (hS p p.property).2).1.mp (hS p p.property).1⟩
    inj' := by
      intro p q h
      exact Subtype.ext (congrArg (λ t : vaF ↦ (t:ℂ)) h)
  }
  have h := aggregate region hl (S.attach.map e)
  rw [sum_map] at h
  rw [show (6/25:ℝ)=0.239+1/1000 by norm_num]
  apply absorb_linear ht (by linarith) he
  apply Qc _ h
  apply Qa _ (Qx _)
  rw [← sum_attach]
  exact Q8 (Zw rfl λ p _ ↦ by
    rw [(match_zeta (hS p p.property).2).2]
    rfl)

theorem short_prime (region : Region) : OMA.R_oeis_a182749_R3.H1 := by
  intro x hx _
  have f9 : 1 ≤ x := Qc (one_le_pow₀ (by norm_num)) hx
  have h := prime_of_mean (d := 1) f9 (start_log hx) le_rfl (by norm_num)
    (λ   t ht ↦  by
      rw [one_mul]
      linarith only [(Xc.mp (result region t (hx.trans ht))).1])
    (λ   t ht ↦  by
      rw [one_mul]
      linarith only [(Xc.mp (result region t (hx.trans ht))).2])
  simpa only [mul_one] using h

end Six
namespace Six
open Real
open ArithmeticFunction hiding log
noncomputable def neglog (σ t : ℝ) :=
  let z : ℂ := ⟨σ,t⟩
  (-deriv riemannZeta z / riemannZeta z).re

noncomputable def amp (σ : ℝ) (n : ℕ) := (Λ n:ℝ) * exp (-(log n * σ))

theorem series (σ t : ℝ) (hs : 1 < σ) :
    HasSum (λ n ↦ amp σ n * cos (t*log n)) (neglog σ t) := by
  let s : ℂ := ⟨σ,t⟩
  have cy : 1 < s.re := hs
  have c3 : HasSum (LSeries.term (λ n ↦ (Λ n:ℂ)) s)
      (-deriv riemannZeta s / riemannZeta s) := by
    rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div cy]
    exact (LSeriesSummable_vonMangoldt cy).hasSum
  have h := Complex.reCLM.hasSum c3
  refine h.congr_fun ?_
  intro n
  symm
  change (LSeries.term (λ n ↦ (Λ n:ℂ)) s n).re = _
  rcases X0 n 0 with rfl|hn
  · simp [amp]
  · rw [ZI                      hn,Xw                          (by exact_mod_cast hn : (n:ℂ) ≠ 0)]
    rw [show Complex.log (n:ℂ) = (log (n:ℝ):ℂ) by
          simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Qj n)).symm,
        div_eq_mul_inv,← Complex.exp_neg]
    simp only [amp,Complex.re_ofReal_mul,Complex.exp_re,Complex.neg_re,Complex.neg_im,
      Complex.im_ofReal_mul,cos_neg,s]
    ring_nf

noncomputable def diff (σ b T : ℝ) := neglog σ T - 0.4465*neglog b T

theorem nonnegative {σ b : ℝ} (hs : 1 < σ) (hb : σ ≤ b) (T : ℝ) :
    0 ≤ 11.01814792*diff σ b 0 + 18.798816*diff σ b T +
      11.5352*diff σ b (2*T) + 4.72*diff σ b (3*T) + diff σ b (4*T) := by
  have h (u : ℝ) : HasSum (λ n ↦ (amp σ n - 0.4465*amp b n)*cos (u*log n))
      (diff σ b u) := by
    have he := (series σ u hs).sub ((series b u (hs.trans_le hb)).mul_left 0.4465)
    exact he.congr_fun (by intro n; ring)
  have he := (((((h 0).mul_left 11.01814792).add ((h T).mul_left 18.798816)).add
    ((h (2*T)).mul_left 11.5352)).add ((h (3*T)).mul_left 4.72)).add (h (4*T))
  rw [← he.tsum_eq]
  apply Zb
  intro n
  have hn : 0 ≤ log (n:ℝ) := by
    rcases X0 n 0 with rfl|hn
    · simp
    exact Qs (by exact_mod_cast XJ.mpr hn)
  have hm : 0 ≤ (Λ n:ℝ) := vonMangoldt_nonneg
  have ha : 0 ≤ amp σ n - 0.4465*amp b n := by
    apply QX.mpr
    apply Qc (XL (show 0 ≤ amp b n by unfold amp; positivity) (by norm_num))
    apply Qa _ hm
    exact Qq.mpr (neg_le_neg (Qa hb hn))
  have h4 : cos (4*T*log n) = 8*cos (T*log n)^4-8*cos (T*log n)^2+1 := by
    rw [show 4*T*log n = 2*(2*(T*log n)) by ring,cos_two_mul,cos_two_mul]
    ring
  simp only [zero_mul,cos_zero,mul_one,h4,show 2*T*log n = 2*(T*log n) by ring,
    show 3*T*log n = 3*(T*log n) by ring,cos_two_mul,cos_three_mul]
  linarith only [Qk ha (Shifted.poly (cos (T*log n)))]
end Six

namespace Six
open Complex ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Filter Topology
open scoped ComplexConjugate

theorem zetaDeriv (n : ℕ) : conj ∘ iteratedDeriv n riemannZeta ∘ conj =
    iteratedDeriv n riemannZeta := by
  induction n with
  | zero =>
    ext z; simp [riemannZeta_conj]
  | succ n ih =>
    rw [iteratedDeriv_succ,← deriv_conj_conj, ih]

def zstar (p : vaF) : vaF := ⟨conj p.val, by
  have hh : 2 ≤ |(conj p.val).im| := by simpa using far p
  apply (match_zeta hh).1.mp
  rw [riemannZeta_conj,(match_zeta (far p)).1.mpr p.property,map_zero]⟩

theorem zstar_mult (p : vaF) : mult (zstar p) = mult p := by
  have ha (z : vaF) : AnalyticAt ℂ riemannZeta z.val := by
    have hz : z.val ≠ 1 := by
      intro h
      have he := far z
      rw [h] at he
      norm_num at he
    exact analyticOn_riemannZeta z.val hz
  have ht : analyticOrderAt riemannZeta p.val ≠ ⊤ := by
    intro h
    have he := (match_zeta (far p)).2
    unfold analyticOrderNatAt at he
    rw [h] at he
    exact veB p.property he.symm
  have hn := Nat.cast_analyticOrderNatAt ht
  have hm := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha p)).mp hn.symm
  have hz (k : ℕ) : iteratedDeriv k riemannZeta (zstar p).val = 0 ↔
      iteratedDeriv k riemannZeta p.val = 0 := by
    have h := congrFun (zetaDeriv k) p.val
    change conj (iteratedDeriv k riemannZeta (zstar p).val) = _ at h
    rw [← h,map_eq_zero]
  have ho := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha (zstar p))
    (n := analyticOrderNatAt riemannZeta p.val)).mpr
    ⟨λ k hk ↦ (hz k).mpr (hm.1 k hk),λ h ↦ hm.2 ((hz _).mp h)⟩
  unfold mult
  rw [← (match_zeta (far p)).2,← (match_zeta (far (zstar p))).2]
  exact congrArg (λ t : ℕ ↦ (t:ℝ)) (by
    unfold analyticOrderNatAt at *
    rw [ho,ENat.toNat_natCast])

noncomputable def revZ (p : vaF) := reflect (zstar p)

theorem revZ_re (p : vaF) : (revZ p).val.re = 1-p.val.re := by
  change (1-conj p.val).re = _
  simp

theorem revZ_im (p : vaF) : (revZ p).val.im = p.val.im := by
  change (1-conj p.val).im = _
  simp

theorem revZ_mult (p : vaF) : mult (revZ p) = mult p := by
  rw [revZ,mult_reflect,zstar_mult]

noncomputable def mirror : vaF ≃ vaF :=
  Function.Involutive.toPerm revZ (by
    intro p
    apply Subtype.ext
    apply Complex.ext
    · rw [revZ_re,revZ_re]; ring
    · rw [revZ_im,revZ_im])

noncomputable def hc (s t : ℝ) :=
  (deriv van (⟨s,t⟩:ℂ) / van (⟨s,t⟩:ℂ)).re

noncomputable def shiftrow (s t : ℝ) (p : vaF) :=
  mult p * ((s-p.val.re)/((s-p.val.re)^2+(t-p.val.im)^2)
          + p.val.re/(p.val.re^2+p.val.im^2))

theorem row_sum (s t : ℝ) (hs : 1 ≤ s) :
    HasSum (shiftrow s t) (hc s t + (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2) := by
  have a1 : van 0 ≠ 0 := by rw [vcj]; norm_num
  have rh : van (⟨s,t⟩:ℂ) ≠ 0 := by
    intro h
    have h' := (Erdos985.Analytic.vbJ h).2
    change s < 1 at h'
    exact h'.not_ge hs
  obtain ⟨-, b, H⟩ := vcM vbs a1 vek
  obtain ⟨-, e0⟩ := H 0 a1
  obtain ⟨ss, es⟩ := H (⟨s,t⟩:ℂ) rh
  have hz : ∀ ρ : vaF, (analyticOrderNatAt van ρ : ℂ) * (1 / (0 - (ρ : ℂ)) + 1 / ρ) = 0 := by
    intro ρ; simp
  simp only [hz, tsum_zero, add_zero, vfn, vcj, div_one] at e0
  have hb : b.re = -((2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2) := by
    have dn : completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1 := by
      rw [← completedRiemannZeta₀_one_sub]; norm_num
    have := vbX
    rw [← e0, dn, neg_re]
    rw [show (2 * completedRiemannZeta₀ 1).re = 2 * (completedRiemannZeta₀ 1).re by
      simp [mul_re]] at this
    linarith
  have f3 := Complex.reCLM.hasSum ss.hasSum
  simp only [Complex.reCLM_apply] at f3
  unfold hc
  rw [es,add_re,hb,neg_add_eq_sub, ZR]
  refine f3.congr_fun λ p ↦ ?_
  simp only [shiftrow, mult, mul_re,natCast_re,natCast_im,zero_mul,sub_zero,add_re,one_div,
    inv_re,normSq_apply,sub_re,sub_im]
  ring

noncomputable def kr (s t : ℝ) (p : vaF) :=
    mult p * Shifted.kernel s p.val.re (t-p.val.im)

theorem kernel_sum {s : ℝ} (hs : 1 ≤ s) (t : ℝ) : HasSum (kr s t) (2*hc s t) := by
  have h := row_sum s t hs
  have h' := (mirror.hasSum_iff (f := shiftrow s t)).mpr h
  have he := (h.add h').sub mass
  rw [show hc s t + (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2 +
      (hc s t + (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2) -
       (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi)) = 2*hc s t by ring] at he
  refine he.congr_fun λ p ↦ ?_
  change kr s t p = shiftrow s t p + shiftrow s t (revZ p) - pair 1 p
  unfold kr shiftrow pair Shifted.kernel
  rw [revZ_mult,revZ_im,revZ_re,show s-(1-p.val.re)=s-1+p.val.re by ring]
  ring

theorem ksub {r : ℝ} (hr : 0 < r) (hu : r ≤ 13/120) (t : ℝ) :
    let s := 1+r
    let b := 1.619+0.93*r
    0 ≤ hc s t - 0.4465*hc b t ∧
    ∀ p : vaF, p.val.im = t → 1/2 < p.val.re →
      1/(s-p.val.re) ≤ hc s t - 0.4465*hc b t := by
  classical
  intro s b
  have hs : 1 ≤ s := by unfold s; linarith
  have hb : 1 ≤ b := by unfold b; linarith
  have h := (kernel_sum hs t).sub ((kernel_sum hb t).mul_left 0.4465)
  let f (p : vaF) := kr s t p - 0.4465 * kr b t p
  have hn (p : vaF) : 0 ≤ f p := by
    obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.property
    have hp := (Shifted.numerical hr hu h0.le h1.le).1 (t-p.val.im)
    unfold f kr s b
    linarith only [Qa hp (vaJ p)]
  constructor
  · have hh : 0 ≤ ∑' i, f i := Zb hn
    change HasSum f _ at h
    rw [h.tsum_eq] at hh
    linarith
  intro p hi hp
  have f1 : p ≠ revZ p := by
    intro hh
    have hq := congrArg (λ q : vaF ↦ q.val.re) hh
    change p.val.re = (revZ p).val.re at hq
    rw [revZ_re] at hq
    linarith
  have he : f (revZ p) = f p := by
    unfold f kr Shifted.kernel
    rw [revZ_mult,revZ_im,revZ_re,show s-(1-p.val.re)=s-1+p.val.re by ring,
      show b-(1-p.val.re)=b-1+p.val.re by ring,
      show s-1+(1-p.val.re)=s-p.val.re by ring,show b-1+(1-p.val.re)=b-p.val.re by ring]
    ring
  change HasSum f _ at h
  have f0 := h.summable.sum_le_tsum {p,revZ p} (λ i _ ↦ hn i)
  rw [Finset.sum_pair f1,he,h.tsum_eq] at f0
  have hf : 1/(s-p.val.re) ≤ f p := by
    obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.property
    have a4 : 0 < s-p.val.re := by linarith
    have dc := (Shifted.numerical hr hu h0.le h1.le).2
    have hsc := Qb (one_le_mult p)
      (show 0 ≤ 1/(s-p.val.re) by positivity)
    unfold f kr
    rw [hi,sub_self]
    unfold s b at *
    linarith only [hsc,Qa dc (vaJ p)]
  linarith only [f0,hf]
end Six

namespace Six
open Real Filter Topology Finset Erdos985.Analytic.BoundsAux
noncomputable def pot (x y : ℝ) := (log (x^2+y^2))/2
noncomputable def rat (x y : ℝ) := x/(x^2+y^2)

theorem one_cell {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < |y|) :
    let e := pot (x+1) y - pot x y - rat x y
    let b := 1/(x+|y|-1) - 1/(x+|y|)
    (-3*b ≤ e ∧ e ≤ b) := by
  have a1 : 0 < x := by linarith
  have hp : 0 < x+|y|-1 := by linarith
  have hq : 0 < x+|y| := by linarith
  have hd : 0 < x^2+y^2 := by positivity
  have he : 0 < (x+1)^2+y^2 := by positivity
  have hu : 0 < ((x+1)^2+y^2)/(x^2+y^2) := by positivity
  have hb : 1/(2*(x^2+y^2)) ≤ 1/(x+|y|-1) - 1/(x+|y|) := by
    field_simp
    linarith only [Qx (x-|y|),sq_abs y,hq]
  have j4 : -3*(1/(2*(x^2+y^2))) ≤
      (1-(((x+1)^2+y^2)/(x^2+y^2))⁻¹)/2 - rat x y := by
    unfold rat
    rw [inv_div]
    field_simp
    linarith only [hx,Qx y]
  have o9 := Q7 hu
  have et := Z9 hu
  rw [Zr he.ne' hd.ne'] at o9 et
  have k6 : (((x+1)^2+y^2)/(x^2+y^2)-1)/2 - rat x y = 1/(2*(x^2+y^2)) := by
    unfold rat
    field_simp
    ring
  dsimp only [pot]
  constructor <;> linarith only [hb,j4,k6,o9,et]

theorem many_cells {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < |y|) (n : ℕ) :
    let e := pot (x+n) y - pot x y - ∑ k ∈ range n, rat (x+k) y
    (-3/|y| ≤ e ∧ e ≤ 1/|y|) := by
  have step (k : ℕ) := one_cell (show 1 ≤ x + k by exact hx.trans (Qr
    (Qj k))) hy
  let a (k : ℕ) := 1/(x+k+|y|-1)
  let f (k : ℕ) := pot (x+k) y
  have ha (k : ℕ) : a (k+1) = 1/(x+k+|y|) := by
    unfold a
    push_cast
    ring
  have hf (k : ℕ) : f (k+1) = pot (x+k+1) y := by
    unfold f
    push_cast
    rw [add_assoc]
  have h0 : a 0 - a n ≤ 1/|y| := by
    have h : a 0 ≤ 1/|y| := by
      unfold a
      apply Qy hy
      norm_num
      linarith
    have h' : 0 ≤ a n := one_div_nonneg.mpr (by linarith [Qj (α:=ℝ) n])
    linarith
  have j4 : -3*∑ k ∈ range n, (a k-a (k+1)) ≤
      (∑ k ∈ range n, (f (k+1)-f k)) - ∑ k ∈ range n, rat (x+k) y := by
    rw [QO,← Zy]
    apply Qt
    intro k _
    rw [ha,hf]
    exact (step k).1
  have o9 : (∑ k ∈ range n, (f (k+1)-f k)) - ∑ k ∈ range n, rat (x+k) y ≤
      ∑ k ∈ range n, (a k-a (k+1)) := by
    rw [← Zy]
    apply Qt
    intro k _
    rw [ha,hf]
    exact (step k).2
  rw [sum_range_sub,Xf] at j4 o9
  simp only [f,Nat.cast_zero,add_zero] at j4 o9
  dsimp
  simp only [div_eq_mul_inv, one_mul] at h0 ⊢
  constructor <;> linarith only [h0,j4,o9]
end Six

namespace Six
open Real Filter Topology Finset Erdos985.Analytic.BoundsAux
theorem limit_pot (x y : ℝ) (hx : 1 ≤ x) :
    Tendsto (λ n : ℕ ↦ pot (x+n) y - log n) atTop (𝓝 0) := by
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat x).add_const 1
  have h2 := tendsto_const_div_atTop_nhds_zero_nat y
  have h3 := (h1.pow 2).add (h2.pow 2)
  norm_num at h3
  have h := (h3.log (by norm_num)).div_const 2
  rw [Real.log_one,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have r6 : 0 < (n:ℝ) := by positivity
  change log ((x/n+1)^2+(y/n)^2)/2 = _
  rw [show (x/n+1)^2+(y/n)^2 = ((x+n)^2+y^2)/(n:ℝ)^2 by field_simp]
  unfold pot
  have a1 : 0 < x := by linarith
  rw [Zr (by positivity) (by positivity),Qn]
  push_cast
  ring

theorem expansion {w : ℂ} (hw : 1 ≤ w.re) :
    Tendsto (λ n : ℕ ↦ log n - ∑ k ∈ range n, rat (w.re+k) w.im)
      atTop (𝓝 (Complex.digamma w).re) := by
  have hh := Complex.reCLM.hasSum (vgs (w:=w) (by linarith))
  rw [Complex.digamma_one] at hh
  simp only [Complex.reCLM_apply,Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at hh
  have he : HasSum (λ k : ℕ ↦ 1 / ((k:ℝ)+1) - rat (w.re+k) w.im)
      ((Complex.digamma w).re - -Real.eulerMascheroniConstant) := by
    refine hh.congr_fun λ k ↦ ?_
    rw [show (k:ℂ)+1 = (((k:ℝ)+1:ℝ):ℂ) by push_cast; rfl,
      ← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
    simp only [rat,one_div,Complex.ofReal_one,Complex.inv_re,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,zero_add]
    ring
  have ha : ∀ n, ∑ k ∈ range n, 1/((k:ℝ)+1) = (harmonic n:ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,harmonic_succ];push_cast;ring
  have ht := he.tendsto_sum_nat.sub XU
  simp only [Zy,ha] at ht
  rw [show (Complex.digamma w).re - -Real.eulerMascheroniConstant -
      Real.eulerMascheroniConstant = (Complex.digamma w).re by ring] at ht
  exact ht.congr (λ n ↦ by ring)

theorem digamma_bounds {w : ℂ} (hw : 1 ≤ w.re) (hy : 0 < |w.im|) :
    -3/|w.im| ≤ (Complex.digamma w).re - pot w.re w.im ∧
    (Complex.digamma w).re - pot w.re w.im ≤ 1/|w.im| := by
  have h := ((limit_pot w.re w.im hw).add (expansion hw)).sub_const (pot w.re w.im)
  rw [zero_add] at h
  constructor
  · apply ge_of_tendsto h
    exact Qe λ n ↦ by linarith only [(many_cells hw hy n).1]
  · apply le_of_tendsto h
    exact Qe λ n ↦ by linarith only [(many_cells hw hy n).2]
end Six

namespace Six
open ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Real Finset
noncomputable def dg (s t : ℝ) :=
  (Complex.digamma (⟨s/2+1,t/2⟩:ℂ)).re

theorem decomp {s : ℝ} (hs : 1 < s) (t : ℝ) :
    neglog s t = (s-1)/((s-1)^2+t^2) + dg s t/2 - log π/2 - hc s t := by
  let z : ℂ := ⟨s,t⟩
  have hz : 1 < z.re := hs
  have hw : ∀ m : ℕ, z/2 ≠ -(m:ℂ) := by
    intro m h
    have he := congrArg Complex.re h
    simp at he
    linarith [Qj (α:=ℝ) m]
  have k6 : (⟨s/2+1,t/2⟩:ℂ) = z/2+1 := by
    apply Complex.ext <;> simp [z]
  have h : -deriv riemannZeta z / riemannZeta z =
      1/(z-1) + Complex.digamma (z/2+1)/2 - (log π:ℂ)/2 - deriv van z / van z := by
    rw [neg_div,vcv hz,vfk,Xs _ hw,inv_div]
    ring
  unfold dg neglog hc
  rw [k6]
  have hh := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.add_re,one_div,Complex.inv_re,
    Complex.normSq_apply,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
    Complex.div_ofNat_re,Complex.ofReal_re] at hh
  change (-deriv riemannZeta z / riemannZeta z).re = _
  rw [hh]
  simp only [z,Xg]

theorem axis_cost {s : ℝ} (hs : 1 < s) :
    0 ≤ hc s 0 ∧ hc s 0 ≤ s/19 := by
  have h := kernel_sum hs.le 0
  have hq := quadratic.2
  have j4 (p : vaF) : 0 ≤ kr s 0 p := by
    obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.property
    have hp := vaJ p
    have ha : 0 < s - p.val.re := by linarith
    have hb : 0 < s - 1 + p.val.re := by linarith
    unfold kr Shifted.kernel
    positivity
  have o9  (p : vaF) : kr s 0 p ≤ 2*s*(mult p/p.val.im^2) := by
    obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.property
    have hh := ordinate p
    have ha : 0 < s - p.val.re := by linarith
    have hb : 0 < s - 1 + p.val.re := by linarith
    have hi {a : ℝ} (ha : 0 < a) (hb : a ≤ s) :
        a/(a^2+(0-p.val.im)^2) ≤ s/p.val.im^2 := by
      rw [zero_sub,neg_sq]
      exact div_le_div₀ (by linarith) hb (by linarith) (QR (Qx _))
    unfold kr Shifted.kernel
    apply Qc (Qa
      (QC (hi ha (by linarith)) (hi hb (by linarith))) (vaJ p))
    exact Q8 (by ring)
  have hl : 0 ≤ ∑' p, kr s 0 p := Zb j4
  have hu := h.summable.tsum_le_tsum o9 (hq.1.mul_left (2*s))
  rw [h.tsum_eq] at hl hu
  rw [QK] at hu
  constructor <;> linarith only [hl,hu,Qa hq.2 (by linarith : 0 ≤ s)]
end Six

namespace Six
open Real Erdos985.Analytic.BoundsAux Erdos985.Analytic.PrincipalAux Finset

noncomputable def rise (x : ℝ) := ∑ k ∈ range 15, 1/(x+k)

theorem rise_anti {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) : rise b ≤ rise a := by
  apply Qt
  intro k _
  exact Qy (by positivity) (by linarith)

theorem real_dg {s : ℝ} (hs : 1 < s) :
    let x := s/2+1
    log (x+14) - rise x ≤ dg s 0 ∧ dg s 0 ≤ log (x+15) - rise x := by
  intro x
  have hx : 0 < x := by unfold x;linarith
  have hn : ∀ m : ℕ, (x:ℂ) ≠ -(m:ℂ) := by
    intro m he
    have h := congrArg Complex.re he
    simp at h
    linarith [Qj (α:=ℝ) m]
  have hd : dg s 0 + rise x = rD (x+15) := by
    have h := Complex.digamma_apply_add_nat hn 15
    have he : (x:ℂ) + (↑(15:ℕ):ℂ) = ((x+15:ℝ):ℂ) := by push_cast;rfl
    rw [he,veS (by positivity)] at h
    have ha : (⟨s/2+1,(0:ℝ)/2⟩:ℂ) = (x:ℂ) := by apply Complex.ext <;> simp [x]
    have hh (k : ℕ) : ((x:ℂ)+k)⁻¹ = ((1/(x+k):ℝ):ℂ) := by push_cast;rw [one_div]
    simp only [hh,← Complex.ofReal_sum] at h
    unfold dg rise
    rw [ha]
    simpa only [Complex.add_re,Complex.ofReal_re] using (congrArg Complex.re h.symm)
  have he := veX (show 1 < x+15 by linarith)
  rw [show x+15-1 = x+14 by ring] at he
  constructor <;> linarith only [hd,he.1,he.2]

theorem log16 : 2.772 ≤ log 16 ∧ log 16 ≤ 2.773 := by
  rw [show (16:ℝ) = 2^4 by norm_num,Qn]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith only [Zd,log_two_gt_d9]

theorem axis_upper {s : ℝ} (hs : 1 < s) (hu : s ≤ 1.11) : dg s 0 ≤ 0.12 := by
  have hb := rise_anti (show 0 < s/2+1 by linarith) (show s/2+1 ≤ 1.555 by linarith)
  have hh := vgk (show 0 < s/2+1+15 by linarith) (show (0:ℝ)<16 by norm_num)
  have he : 2.773 + 0.555/16 - rise 1.555 ≤ 0.12 := by norm_num [rise,sum_range_succ]
  linarith only [(real_dg hs).2, hb, hh, log16.2, he,hu]

theorem axis_lower {b : ℝ} (hb : 1.619 ≤ b) : 0.25 ≤ dg b 0 := by
  have h := rise_anti (show (0:ℝ) < 1.8 by norm_num) (show 1.8 ≤ b/2+1 by linarith)
  have hl := Ql (show (0:ℝ)<15.8 by norm_num)
    (show 15.8 ≤ b/2+1+14 by linarith)
  have hh := vgk (show (0:ℝ) < 16 by norm_num) (show (0:ℝ)<15.8 by norm_num)
  have he : 0.25 ≤ 2.772 - (16/15.8-1) - rise 1.8 := by norm_num [rise,sum_range_succ]
  linarith only [(real_dg (show 1 < b by linarith)).1,h,hl,hh,log16.1,he]

theorem zero_bound {r : ℝ} (hr : 0 < r) (hu : r ≤ 13/120) :
    diff (1+r) (1.619+0.93*r) 0 ≤ 1/r-0.88 := by
  let s := 1+r
  let b := 1.619+0.93*r
  have hs : 1 < s := by unfold s;linarith
  have hb : 1 < b := by unfold b;linarith
  have hbs : b ≤ 1.72 := by unfold b;linarith
  have h (x : ℝ) (hx : 1 < x) :
      neglog x 0 = 1/(x-1) + dg x 0/2 - log π/2 - hc x 0 := by
    rw [decomp hx,show (x-1)/((x-1)^2+(0:ℝ)^2) = 1/(x-1) by
      have hp : 0 < x-1 := by linarith
      rw [sq (0:ℝ),zero_mul,add_zero];field_simp]
  have hn := Qy (show 0 < b-1 by linarith)
    (show b-1 ≤ 0.72 by linarith)
  change neglog s 0 - 0.4465*neglog b 0 ≤ _
  rw [h s hs,h b hb,show s-1=r by unfold s;ring]
  linarith only [hn,hbs,(axis_cost hs).1,(axis_cost hb).2,vhQ,
    axis_lower (show 1.619 ≤ b by unfold b;linarith),
    axis_upper hs (by unfold s;linarith)]
end Six

namespace Six
open ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Real
theorem pot_cost {s t : ℝ} (hs : 1 < s) (ht : 0 < t) :
    log t - log 2 ≤ pot (s/2+1) (t/2) ∧
    pot (s/2+1) (t/2) ≤ log t - log 2 + (s+2)^2/(2*t^2) := by
  have ha : 0 < (t/2)^2 := by positivity
  have hb : 0 < (s/2+1)^2+(t/2)^2 := by positivity
  have he : log ((t/2)^2) = 2*(log t - log 2) := by
    rw [Qn,Zr ht.ne' (by norm_num)]
    norm_num
  have h := BoundsAux.vgk hb ha
  have hq : ((s/2+1)^2+(t/2)^2)/(t/2)^2-1 = 2*((s+2)^2/(2*t^2)) := by
    field_simp
    ring
  unfold pot
  constructor
  · linarith only [he,Ql ha (QR (Qx (s/2+1)))]
  · linarith only [he,h,hq]

theorem positive_cost {s t : ℝ} (hs : 1 < s) (ht : 0 < t) :
    let l := log t-log 2
    let a := neglog s t + hc s t + log π/2
    l/2-3/t ≤ a ∧
      a ≤ l/2+1/t+((s-1)+(s+2)^2/4)/t^2 := by
  have hh := digamma_bounds (w:=⟨s/2+1,t/2⟩) (by change 1 ≤ s/2+1;linarith)
    (by change 0 < |t/2|;rw [Zj (by positivity)];positivity)
  change -3/|t/2| ≤ dg s t - pot (s/2+1) (t/2) ∧
    dg s t - pot (s/2+1) (t/2) ≤ 1/|t/2| at hh
  rw [Zj (by positivity : 0<t/2)] at hh
  have hp : 0 < s-1 := by linarith
  have j4 : 0 ≤ (s-1)/((s-1)^2+t^2) := by positivity
  have o9 : (s-1)/((s-1)^2+t^2) ≤ (s-1)/t^2 :=
    div_le_div₀ hp.le le_rfl (by positivity) (QR (Qx _))
  have da := pot_cost hs ht
  rw [decomp hs]
  dsimp only
  have h1 := hh.1
  have h2 := hh.2
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul] at h1 h2 da j4 o9 ⊢
  constructor <;> linarith only [h1,h2,da.1,da.2,j4,o9]

theorem high_cost {r t : ℝ} (hr : 0 < r) (hu : r ≤ 13/120) (ht : 4 ≤ t) :
    let s := 1+r
    let b := 1.619+0.93*r
    diff s b t + (hc s t - 0.4465*hc b t) ≤ cap t := by
  intro s b
  have hs : 1 < s := by unfold s; linarith
  have hb : 1 < b := by unfold b; linarith
  have i4 : 0 < t := by linarith
  have ha : s ≤ 1.11 := by unfold s;linarith
  have he : ((s-1)+(s+2)^2/4)/t^2 ≤ 0.65/t := by
    field_simp
    linarith only [ha,ht,pow_le_pow_left₀ (show 0 ≤ s+2 by linarith)
      (show s+2 ≤ 3.11 by linarith) 2]
  have h1 := (positive_cost hs i4).2
  have h2 := (positive_cost hb i4).1
  have hp : 0 < 1/t := by positivity
  unfold cap diff
  simp only [div_eq_mul_inv, one_mul] at h1 h2 he hp ⊢
  linarith only [h1,h2,he,hp,log_two_gt_d9,vhQ]
end Six

namespace Six
open ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Real
theorem strip : Region := by
  intro z hz hy
  let p : vaF := ⟨z, (match_zeta hy).1.mp hz⟩
  let T := |z.im|
  have ht : 4 ≤ T := by
    have he : 19 < z.im^2 := ordinate p
    unfold T
    nlinarith [sq_abs z.im, Z6 z.im]
  have hq : 30 ≤ Q (log T) := Qh _ _
  have hqp : 0 < Q (log T) := by linarith
  have hβ : z.re < 1 := (Erdos985.Analytic.vbJ p.property).2
  change 1 ≤ (1-z.re) * Q (log T)
  by_cases hl : 1/2 < z.re
  swap
  · nlinarith
  obtain ⟨a,hi,he⟩ : ∃ a : vaF, a.val.im = T ∧ a.val.re = z.re := by
    rcases Zn 0 z.im with h|h
    · exact ⟨p,(Q4 h).symm,rfl⟩
    · exact ⟨zstar p,(abs_of_nonpos h).symm,rfl⟩
  let r := 3.25 / Q (log T)
  let s := 1+r
  let b := 1.619+0.93*r
  have hr : 0 < r := by unfold r; positivity
  have hu : r ≤ 13/120 := (div_le_iff₀ hqp).mpr (by linarith)
  have hb : s ≤ b := by unfold s b;linarith
  have hs : 1 < s := by unfold s;linarith
  have hk (u : ℝ) (rx : 4 ≤ u) : diff s b u ≤ cap u := by
    have hm : diff s b u + (hc s u - 0.4465*hc b u) ≤ cap u := high_cost hr hu rx
    exact Qc (Qr (ksub hr hu u).1) hm
  have hm : diff s b T ≤ cap T-1/(s-z.re) := by
    have dc := (ksub hr hu T).2 a hi (by rw [he]; exact hl)
    rw [he] at dc
    exact le_sub_iff_add_le.mpr
      (Qc (QC le_rfl dc) (high_cost hr hu ht))
  exact region_of_estimates ht hβ (zero_bound hr hu) hm (hk (2*T) (by linarith))
    (hk (3*T) (by linarith)) (hk (4*T) (by linarith)) (nonnegative hs hb T)

theorem prime_interval : OMA.R_oeis_a182749_R3.H1 := short_prime strip

end Six

theorem OMA.solution : OMA.R_oeis_a182749_R3.H1 := Six.prime_interval
