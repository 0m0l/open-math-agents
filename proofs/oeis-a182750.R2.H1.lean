import OMAReductions.R_oeis_a182750_R2

-- Credit: @qtyan0721, with OpenAI Codex (GPT-6).
-- The prime-square windows. Below 191 there are forty Proth certificates.
-- At and above 191 the starting point exceeds 2^626, and its logarithm
-- exceeds p. The analytic tail then suffices with room to spare.
-- Adapted under Apache 2.0 from our #326082 (8b21a16046562f0faf4b840f7fd7da5e2a55d04c).
-- Prime power removal from yantisj2, #126226. Proth verifier adapted from xor2k, #178461
-- (fadd05fba7d3342504c3fdf0d878f88036d28ee0), with new witnesses and targets.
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
alias Qi:=Nat.cast_nonneg
alias Qj:=norm_pos_iff
alias Qk:=Real.log_le_log
alias Ql:=Real.rpow_nonneg
alias Qm:=mul_nonneg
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
alias Q0:=mul_div_assoc
alias Q1:=mul_lt_mul_of_pos_left
alias Q2:=Complex.abs_im_le_norm
alias Q3:=lt_of_le_of_lt
alias Q4:=Set.indicator_of_mem
alias Q5:=abs_of_nonneg
alias Q6:=add_le_add
alias Q7:=Real.rpow_le_rpow
alias Q8:=div_le_div_of_nonneg_left
alias Q9:=Real.log_le_sub_one_of_pos
alias QA:=le_of_eq
alias QB:=Finset.sum_range_succ
alias QC:=Finset.mem_filter
alias QD:=div_nonneg
alias QE:=Summable.of_nonneg_of_le
alias QF:=Real.exp_pos
alias QG:=Function.mem_support
alias QH:=inv_nonneg
alias QI:=ne_of_gt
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
alias Zm:=Complex.abs_re_le_norm
alias Zn:=Finset.mem_range
alias Zo:=le_total
alias Zp:=Nat.pos_of_ne_zero
alias Zq:=Real.pi_pos
alias Zr:=div_eq_one_iff_eq
alias Zs:=Real.log_div
alias Zt:=Real.exp_log
alias Zu:=MeasureTheory.integral_tsum_of_summable_integral_norm
alias Zv:=Summable.tsum_le_tsum
alias Zw:=Real.sqrt_nonneg
alias Zx:=Finset.sum_congr
alias Zy:=max_eq_left
alias Zz:=Finset.sum_sub_distrib
alias Z0:=Real.rpow_neg
alias Z1:=MeasureTheory.integral_nonneg
alias Z2:=Real.log_le_iff_le_exp
alias Z3:=MeromorphicOn.divisor_apply
alias Z4:=tsum_congr
alias Z5:=mul_one_div_cancel
alias Z6:=eq_neg_of_add_eq_zero_left
alias Z7:=abs_nonneg
alias Z8:=Real.log_two_gt_d9
alias Z9:=intervalIntegral.integral_add_adjacent_intervals
alias ZA:=Real.one_sub_inv_le_log_of_pos
alias ZB:=norm_sub_le
alias ZC:=Finset.sum_add_distrib
alias ZD:=Complex.real_smul
alias ZE:=one_div_lt_one_div_of_lt
alias ZF:=Summable.of_norm_bounded
alias ZG:=Real.rpow_one
alias ZH:=Filter.eventually_of_mem
alias ZI:=Complex.continuous_re
alias ZJ:=LSeries.term_of_ne_zero
alias ZK:=min_le_right
alias ZL:=max_eq_right
alias ZN:=le_of_not_gt
alias ZO:=le_mul_of_one_le_right
alias ZP:=Set.mem_univ
alias ZQ:=Nat.floor_le
alias ZR:=MeromorphicOn.AnalyticOnNhd.divisor_nonneg
alias ZS:=Filter.Tendsto.congr'
alias ZT:=sub_add_cancel
alias ZU:=min_le_left
alias ZV:=lt_of_le_of_ne
alias ZW:=Summable.sum_le_tsum
alias ZX:=one_pos
alias ZY:=tendsto_nhds_unique
alias ZZ:=Metric.mem_nhds_iff
alias Xa:=Complex.exp_ne_zero
alias Xb:=continuous_id
alias Xc:=Real.rpow_mul
alias Xd:=div_eq_mul_one_div
alias Xe:=abs_le
alias Xf:=Complex.re_le_norm
alias Xg:=Real.rpow_lt_one_of_one_lt_of_neg
alias Xh:=Finset.sum_range_sub'
alias Xi:=pow_two
alias Xj:=differentiable_id
alias Xk:=Summable.tsum_add
alias Xl:=Nat.le_one_iff_eq_zero_or_eq_one
alias Xm:=Nat.cast_pos
alias Xn:=Real.pi_ne_zero
alias Xo:=Real.one_le_rpow
alias Xp:=Real.exp_nat_mul
alias Xq:=Nat.le_floor_iff
alias Xr:=MeasureTheory.Integrable.mono'
alias Xs:=two_ne_zero
alias Xt:=norm_add_le
alias Xu:=div_le_self
alias Xv:=Complex.digamma_apply_add_one
alias Xw:=Nat.cast_div_le
alias Xx:=Fintype.card_le_of_injective
alias Xy:=mul_pos
alias Xz:=IntervalIntegrable.mono_fun
alias X0:=Complex.cpow_def_of_ne_zero
alias X1:=sub_neg_eq_add
alias X2:=one_le_div
alias X3:=lt_trans
alias X4:=eq_or_ne
alias X5:=Metric.mem_uniformity_dist
alias X6:=Real.rpow_neg_eq_inv_rpow
alias X7:=Metric.mem_sphere
alias X8:=MeasureTheory.ae_restrict_of_forall_mem
alias X9:=Real.pow_div_factorial_le_exp
alias XA:=Nat.floor_one
alias XB:=Nat.card_eq_fintype_card
alias XC:=Metric.ball_subset_ball
alias XD:=Finset.prod_inv_distrib
alias XE:=sub_pos
alias XF:=not_lt_of_ge
alias XG:=norm_tsum_le_tsum_norm
alias XH:=lt_min
alias XI:=Real.sq_sqrt
alias XJ:=Real.lt_log_iff_exp_lt
alias XK:=Real.log_inv
alias XL:=Real.log_exp
alias XM:=Nat.one_le_iff_ne_zero
alias XN:=Nat.ne_of_gt
alias XO:=Nat.cast_pow
alias XP:=mul_le_of_le_one_left
alias XQ:=Finset.sum_range_zero
alias XR:=sub_eq_zero
alias XS:=norm_sum_le
alias XT:=mul_eq_zero
alias XU:=div_ne_zero
alias XV:=differentiable_const
alias XW:=Nat.mul_le_mul_right
alias XX:=Finset.filter_insert
alias XY:=one_div_mul_one_div
alias XZ:=Real.tendsto_harmonic_sub_log
alias Wa:=Real.exp_one_gt_d9
alias Wb:=Nat.pos_iff_ne_zero
alias Wc:=Nat.mul_le_mul_left
alias Wd:=Finset.sum_mul
alias We:=eventually_ne_nhds
alias Wf:=div_mul_eq_mul_div
alias Wg:=WithTop.coe_lt_coe
alias Wh:=Nat.sub_add_cancel
alias Wi:=MeasureTheory.integral_sub
alias Wj:=of_decide_eq_true
alias Wk:=neg_mul
alias Wl:=mul_inv
alias Wm:=inv_pos
alias Wn:=Real.log_pos
alias Wo:=Nat.sub_pos_of_lt
alias Wp:=MulChar.one_apply
alias Wq:=neg_le_of_abs_le
alias Wr:=lt_irrefl
alias Ws:=add_le_add_right
alias Wt:=Nat.succ_le_succ
alias Wu:=Nat.lt_succ_self
alias Wv:=Nat.floor_eq_iff
alias Ww:=MeasureTheory.ae_of_all
alias Wx:=List.all_eq_true
alias Wy:=Finset.mem_image
namespace SquareTheta

theorem prime_of_theta_rise {x y : ℝ} (hx : 0 ≤ x) (r4 : x ≤ y)
    (nv : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ y := by
  classical
  by_contra xv
  have i8 : Nat.primesLE ⌊x⌋₊ = Nat.primesLE ⌊y⌋₊ := by
    ext p
    constructor
    · exact λ hp ↦ Nat.primesLE_mono (Nat.floor_le_floor r4) hp
    · intro hp
      obtain ⟨et, bb⟩ := Nat.mem_primesLE.mp hp
      have hpy := (Xq (hx.trans r4)).mp et
      have hpx : (p : ℝ) ≤ x := ZN λ h ↦ xv ⟨p, bb, h, hpy⟩
      exact Nat.mem_primesLE.mpr ⟨(Xq hx).mpr hpx, bb⟩
  rw [Chebyshev.theta_eq_sum_primesLE x, Chebyshev.theta_eq_sum_primesLE y, i8] at nv
  exact (Wr _ nv)

end SquareTheta

namespace A182749


/-- A lower bound for the increase of ψ across the interval suffices to
force a prime there, by bounding the contribution of higher prime powers. -/
theorem prime_in_interval_of_psi_increase {x y : ℝ} (hx : 1 ≤ x) (r4 : x ≤ y)
    (h : 2 * Real.sqrt y * Real.log y < Chebyshev.psi y - Chebyshev.psi x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ y := by
  have a6 := Chebyshev.psi_sub_theta_le (hx.trans r4)
  have dc := Chebyshev.theta_le_psi x
  apply SquareTheta.prime_of_theta_rise (by linarith) r4
  linarith only [h, a6, dc]

end A182749

def SquareTail : Prop := ∀ x : ℝ, (2:ℝ)^626 ≤ x → 1 < Real.log x →
  ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+2/Real.log x)

namespace SmoothedInterval

open MeasureTheory

/-- Finite majorant version of the integrated explicit formula.
The factor 1 / |rho (rho+1)| is bounded by 1 / |Im rho|^2.
The finite set may depend on t, with both signs counted and multiplicity. -/
def H1: Prop:= ∀ t: ℝ, (2:ℝ)^626 ≤ t →
  ∃ S: Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 2 ≤ |z.im|) ∧
    |(∫ u in (0:ℝ)..t, Chebyshev.psi u) - t^2/2| ≤
      4*t + t^2 * ∑ z ∈ S, (analyticOrderNatAt riemannZeta z: ℝ) *
        Real.exp (-(1-z.re)*Real.log t - 2*Real.log |z.im|)
/-- A second difference of a primitive bounds the rise of a monotone function. -/
theorem secant_rise (f: ℝ → ℝ) (hf: Monotone f) (x h: ℝ) (hh: 0 ≤ h) :
    (∫ u in (0:ℝ)..(x+2*h), f u) + (∫ u in (0:ℝ)..x, f u) -
      2 * (∫ u in (0:ℝ)..(x+h), f u) ≤ h * (f (x+2*h) - f x):= by
  have left:= intervalIntegral.integral_mono_on
    (μ := volume) (f:= λ _ ↦ f x) (g:= f)
    (show x ≤ x+h by linarith) intervalIntegrable_const hf.intervalIntegrable
    (λ _ ht ↦ hf ht.1)
  have right:= intervalIntegral.integral_mono_on
    (μ := volume) (f:= f) (g:= λ _ ↦ f (x+2*h))
    (show x+h ≤ x+2*h by linarith) hf.intervalIntegrable intervalIntegrable_const
    (λ _ ht ↦ hf ht.2)
  rw [QY, smul_eq_mul] at left right
  have split (a b: ℝ): (∫ u in (0:ℝ)..a, f u) + (∫ u in a..b, f u) =
      (∫ u in (0:ℝ)..b, f u) :=
    Z9 hf.intervalIntegrable hf.intervalIntegrable
  linarith only [left, right, split x (x+h), split (x+h) (x+2*h)]

theorem start_log {x: ℝ} (hx: (2:ℝ)^626 ≤ x): 400 ≤ Real.log x:= by
  have he:= Qk (by positivity) hx
  rw [Qn] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he, Z8]

/-- Explicit slack for removing prime powers. -/
theorem sqrt_budget {x: ℝ} (hx: 0 < x) (hl: 400 ≤ Real.log x) :
    800 * (Real.log x)^2 < Real.sqrt x:= by
  have ht:= X9 (Real.log x / 2) (by linarith) 5
  rw [Real.exp_half, Zt hx] at ht
  norm_num [Nat.factorial] at ht
  have h3:= pow_le_pow_left₀ (by norm_num: (0:ℝ) ≤ 400) hl 3
  have a0: (0:ℝ) < (Real.log x)^2:= pow_pos (by linarith) _
  have hh:= Qb h3 a0.le
  linarith only [ht, hh, a0]

theorem power_cost {x h: ℝ} (hx: 1 ≤ x) (hl: 400 ≤ Real.log x)
    (hw: x / Real.log x ≤ h) (hy: x + 2*h ≤ 81/80 * x) :
    2 * Real.sqrt (x+2*h) * Real.log (x+2*h) < h / 100:= by
  have a2: 0 < x:= by linarith
  have y8: 0 < Real.log x:= by linarith
  have hh: 0 < h:= Qf (by positivity) hw
  have hs:= sqrt_budget a2 hl
  have h1: Real.sqrt (x+2*h) ≤ 2 * Real.sqrt x:= by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, XI a2.le]
    linarith
  have h2: Real.log (x+2*h) ≤ 2 * Real.log x:= by
    have ha:= Qk (by positivity: 0 < x+2*h) hy
    rw [Qu (by norm_num) a2.ne'] at ha
    linarith only [ha, hl, Q9 (by norm_num: (0:ℝ) < 81/80)]
  have h3:= Q1 hs (Real.sqrt_pos.mpr a2)
  rw [← sq, XI a2.le] at h3
  calc
    _ ≤ 2 * (2 * Real.sqrt x) * (2 * Real.log x) :=
      Qw         (Qa                        h1 (by norm_num)) h2
        (Qs (by linarith)) (by positivity)
    _ < (x / Real.log x) / 100:= by
      rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ y8]
      linarith only [h3]
    _ ≤ _:= by linarith only [hw]

theorem error_budget {x t d: ℝ} (hx: 0 < x) (hl: 400 ≤ Real.log x)
    (ht: x ≤ t) (rz: t ≤ 81/80*x) :
    (6/25) * (d * (t / Real.log t))^2 ≤ (247/1000) * (d * (x / Real.log x))^2:= by
  have y8: 0 < Real.log x:= by linarith
  have i5:= hx.trans_le ht
  have c0:= Qk hx ht
  have hb: t / Real.log t ≤ 81/80 * (x / Real.log x):= calc
    _ ≤ t / Real.log x:= Q8 i5.le y8 c0
    _ ≤ _:= by rw [← Q0]; exact Qp rz y8.le
  have hl1:= y8.trans_le c0
  rw [mul_pow d, mul_pow d, mul_left_comm (6/25: ℝ), mul_left_comm (247/1000: ℝ)]
  apply Qa _ (Qx d)
  have hs:= pow_le_pow_left₀ (by positivity) hb 2
  linarith only [hs, Qx (x / Real.log x)]

/-- Only the lower bound at the ends and the upper bound at the midpoint
are needed. The assumptions may start at x itself. -/
theorem prime_of_mean {x d: ℝ} (hx: 1 ≤ x) (hl: 400 ≤ Real.log x)
    (hd: 1 ≤ d) (hdu: d ≤ 5/2)
    (lo: ∀ t: ℝ, x ≤ t →
      t^2/2 - (6/25)*(d*(t/Real.log t))^2 ≤ ∫ u in (0:ℝ)..t, Chebyshev.psi u)
    (hi: ∀ t: ℝ, x ≤ t →
      (∫ u in (0:ℝ)..t, Chebyshev.psi u) ≤ t^2/2 + (6/25)*(d*(t/Real.log t))^2) :
    ∃ q: ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x * (1 + (2*d) / Real.log x):= by
  let h:= d * (x / Real.log x)
  have a2: 0 < x:= by linarith
  have y8: 0 < Real.log x:= by linarith
  have hd0: 0 < d:= by linarith
  have hh: 0 < h:= by unfold h; positivity
  have hw: x / Real.log x ≤ h:= le_mul_of_one_le_left (by positivity) hd
  have hy: x + 2*h ≤ 81/80 * x:= by
    have hh' : h ≤ x / 160:= by
      unfold h
      rw [← Q0, div_le_div_iff₀ y8 (by norm_num)]
      linarith only [Qb hdu a2.le,
        Qa hl a2.le]
    linarith
  have ha: x ≤ x+h:= by linarith
  have hb: x ≤ x+2*h:= by linarith
  have er (t: ℝ) (ht: x ≤ t) (rz: t ≤ x+2*h) :
      (6/25)*(d*(t/Real.log t))^2 ≤ (247/1000)*h^2 :=
    error_budget a2 hl ht (rz.trans hy)
  have rise: h / 100 < Chebyshev.psi (x+2*h) - Chebyshev.psi x:= by
    apply (mul_lt_mul_iff_right₀ hh).mp
    have sec:= secant_rise Chebyshev.psi Chebyshev.psi_mono x h hh.le
    linarith only [sec, lo x le_rfl, lo (x+2*h) hb, hi (x+h) ha,
      er x le_rfl hb, er (x+2*h) hb le_rfl, er (x+h) ha (by linarith), sq_pos_of_pos hh]
  rw [show x * (1 + 2*d / Real.log x) = x + 2*h by unfold h; ring]
  exact A182749.prime_in_interval_of_psi_increase hx hb ((power_cost hx hl hw hy).trans rise)

theorem absorb_linear {x I Z c: ℝ} (hx: 0 < x) (hl: 400 ≤ Real.log x)
    (he: |I - x^2/2| ≤ 4*x + x^2*Z) (hz: (Real.log x)^2 * Z ≤ c) :
    |I - x^2/2| ≤ (c+1/1000)*(x/Real.log x)^2:= by
  have y8: 0 < Real.log x:= by linarith
  have hs:= sqrt_budget hx hl
  have hk: 4000 * (Real.log x)^2 ≤ x:= by
    have hb: 5 ≤ Real.sqrt x:= by nlinarith only [hs, hl]
    have ha:= Qb hb (Zw x)
    rw [← sq, XI hx.le] at ha
    linarith only [hs, ha]
  apply he.trans
  rw [div_pow, ← Q0, le_div_iff₀ (by positivity)]
  linarith only [Qa hk hx.le,
    Qa hz (Qx x)]

end SmoothedInterval
theorem Complex.digamma_apply_add_nat {s: ℂ} (hs: ∀ m: ℕ, s ≠ -(m: ℂ)) (n: ℕ) :
    Complex.digamma (s + n) = Complex.digamma s + ∑ k ∈ Finset.range n, (s + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn (m: ℕ): s + (n: ℂ) ≠ -(m: ℂ):= λ h ↦
      hs (m + n) (by push_cast at h ⊢; linear_combination h)
    rw [show s + ((n + 1: ℕ): ℂ) = (s + (n: ℂ)) + 1 by push_cast; ring,
      Xv _ hsn, ih, QB]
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
lemma vfh {r: ℝ} (hr: 0 ≤ r) (b14: r ≤ 1 / 2) (m: ℕ) :
    r ^ (m + 1) / (1 - r) ≤ 2 * r ^ (m + 1):= by
  have a6: 0 ≤ r ^ (m + 1):= QQ hr _
  have tr : (1 / 2: ℝ) ≤ 1 - r:= by linarith
  calc
    r ^ (m + 1) / (1 - r) ≤ r ^ (m + 1) / (1 / 2: ℝ):= by
      exact Q8 a6 (by positivity) tr
    _ = 2 * r ^ (m + 1):= by ring
end Real
namespace Complex
open scoped BigOperators in
lemma vfT {z: ℂ} (hz: ‖z‖ < 1) :
    -log (1 - z) = ∑' n: ℕ, z ^ (n + 1) / (n + 1):= by
  have h:= hasSum_taylorSeries_neg_log hz
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, div_zero, zero_add, Nat.cast_add, Nat.cast_one]
noncomputable
def vap (m: ℕ) (z: ℂ): ℂ :=
  -logTaylor (m + 1) (-z)
@[simp]
lemma vhg (z: ℂ): vap 0 z = 0:= by
  simp [vap, logTaylor_succ, logTaylor_zero]
@[simp]
lemma vgl (m: ℕ): vap m 0 = 0:= by
  simp [vap, logTaylor_at_zero]
lemma vhi (n: ℕ) (z: ℂ) :
    logTaylor (n + 1) (-z) = logTaylor n (-z) - z ^ n / n:= by
  rw [logTaylor_succ, Pi.add_apply]
  have xc: (-1: ℂ) ^ (n + 1) * (-z) ^ n = -z ^ n:= by
    have i9: (-z) ^ n = (((-1: ℂ) * z) ^ n):= by simp
    rw [i9, mul_pow, ← mul_assoc, ← pow_add]
    have a6: (-1: ℂ) ^ (n + 1 + n) = (-1: ℂ):= by
      rw [show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [a6]
    ring
  rw [show (-1: ℂ) ^ (n + 1) * (-z) ^ n / n = -(z ^ n / n) by
    rw [xc]
    ring]
  abel
lemma vfy (m: ℕ) (z: ℂ) :
    logTaylor (m + 1) (-z) = -∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1):= by
  induction m with
  | zero =>
      simp [logTaylor_succ, logTaylor_zero]
  | succ m hm =>
      rw [vhi, hm, QB]
      have b5: ((m + 1: ℕ): ℂ) = (1 + (m: ℂ)):= by
        simp [Nat.cast_add, Nat.cast_one, add_comm]
      rw [b5]
      ring_nf
lemma vdb (m: ℕ) (z: ℂ) :
    vap m z = ∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1):= by
  simpa [vap] using congrArg Neg.neg (vfy m z)
lemma vfA (m: ℕ) (z: ℂ) :
    HasDerivAt (vap m) (∑ j ∈ Finset.range m, z ^ j) z:= by
  cases m with
  | zero =>
      have j0: vap 0 = λ _: ℂ ↦ (0: ℂ):= by
        funext w
        exact vhg w
      simpa [j0] using (hasDerivAt_const z (c:= (0: ℂ)))
  | succ m =>
      have c4   :
          (∑ j ∈ Finset.range (m + 1), z ^ j) =
            ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (-z) ^ j:= by
        refine Zx rfl ?_
        intro j hj
        symm
        calc
          (-1: ℂ) ^ j * (-z) ^ j = (-1: ℂ) ^ j * (((-1: ℂ) * z) ^ j):= by simp
          _ = ((-1: ℂ) ^ j * (-1: ℂ) ^ j) * z ^ j:= by rw [mul_pow]; ring
          _ = z ^ j:= by
                rw [← pow_add, show j + j = 2 * j by omega, pow_mul]
                norm_num
      rw [c4]
      simpa [vap] using!
        (((hasDerivAt_logTaylor (m + 1) (-z)).comp z (hasDerivAt_neg z)).neg)
lemma vcP (m: ℕ) :
    Differentiable ℂ (λ z: ℂ ↦ vap m z):= by
  intro z
  exact (vfA m z).differentiableAt
noncomputable
def vaI (m: ℕ) (z: ℂ): ℂ :=
  ∑' k, z ^ (m + 1 + k) / (m + 1 + k)
lemma vhH {z: ℂ} (hz: ‖z‖ < 1) (m: ℕ) :
    Summable (λ k ↦ z ^ (m + 1 + k) / ((m + 1 + k): ℂ)):= by
  have cb: Summable (λ k: ℕ ↦ ‖z‖ ^ k) :=
    Zc (norm_nonneg z) hz
  refine ZF (g:= λ k ↦ ‖z‖ ^ k) cb ?_
  intro k
  rw [norm_div, norm_pow]
  have h1: (1: ℝ) ≤ (m + 1 + k: ℝ):= by
    have: (0: ℝ) ≤ (m + k: ℝ):= by positivity
    nlinarith
  have a5: ‖(↑m + 1 + ↑k: ℂ)‖ = (m + 1 + k: ℝ):= by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (Complex.norm_natCast (m + 1 + k))
  rw [a5]
  calc
    ‖z‖ ^ (m + 1 + k) / (m + 1 + k: ℝ) ≤ ‖z‖ ^ (m + 1 + k):= by
      exact Xu (QQ (norm_nonneg z) _) h1
    _ = ‖z‖ ^ (m + 1) * ‖z‖ ^ k:= by rw [pow_add]
    _ ≤ 1 * ‖z‖ ^ k:= by
          refine Qb ?_ (QQ (norm_nonneg z) k)
          exact pow_le_one₀ (norm_nonneg z) (Qg hz)
    _ = ‖z‖ ^ k:= one_mul _
lemma vhX {z: ℂ} (hz: ‖z‖ < 1) (m: ℕ) :
    ‖vaI m z‖ ≤ ‖z‖ ^ (m + 1) / (1 - ‖z‖):= by
  dsimp only [vaI]
  have n1: Summable (λ k ↦ ‖z‖ ^ (m + 1 + k)):= by
    simpa [pow_add] using
      (Zc (norm_nonneg z) hz).mul_left (‖z‖ ^ (m + 1))
  have k9:              Summable (λ k ↦ ‖z ^ (m + 1 + k) / ((m + 1 + k): ℂ)‖):= by
    refine QE (λ _ ↦ norm_nonneg _) ?_ n1
    intro k
    rw [norm_div, norm_pow]
    have a5: ‖(↑m + 1 + ↑k: ℂ)‖ = (m + 1 + k: ℝ):= by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (m + 1 + k))
    rw [a5]
    have hm: 1 ≤ (m + 1 + k: ℝ):= by
      have: (0: ℝ) ≤ (m + k: ℝ):= by positivity
      nlinarith
    exact Xu (QQ (norm_nonneg z) _) hm
  calc
    ‖∑' k, z ^ (m + 1 + k) / ((m + 1 + k): ℂ)‖
        ≤ ∑' k, ‖z ^ (m + 1 + k) / ((m + 1 + k): ℂ)‖ :=
          XG k9
    _ ≤ ∑' k, ‖z‖ ^ (m + 1 + k):= by
          refine k9.tsum_le_tsum ?_ n1
          intro k
          rw [norm_div, norm_pow]
          have hm: 1 ≤ (m + 1 + k: ℝ):= by
            have: (0: ℝ) ≤ (m + k: ℝ):= by positivity
            nlinarith
          have a5: ‖(↑m + 1 + ↑k: ℂ)‖ = (m + 1 + k: ℝ):= by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
              (Complex.norm_natCast (m + 1 + k))
          rw [a5]
          exact Xu (QQ (norm_nonneg z) _) hm
    _ = ‖z‖ ^ (m + 1) / (1 - ‖z‖):= by
          have nc :
              (λ k ↦ ‖z‖ ^ (m + 1 + k)) = λ k ↦ ‖z‖ ^ (m + 1) * ‖z‖ ^ k:= by
            ext k
            rw [pow_add]
          rw [nc, QK]
          have cb:= hasSum_geometric_of_lt_one (norm_nonneg z) hz
          rw [cb.tsum_eq, div_eq_mul_inv]
lemma vcn {z: ℂ} (hz: ‖z‖ < 1) (rg: ‖z‖ ≤ 1 / 2) (m: ℕ) :
    ‖vaI m z‖ ≤ 2 * ‖z‖ ^ (m + 1) :=
  (vhX hz m).trans (Real.vfh (norm_nonneg z) rg m)
lemma vcw (m: ℕ) (z: ℂ) :
    ‖vap m z‖ ≤ (m: ℝ) * max 1 (‖z‖ ^ m):= by
  have c4 :
      ‖vap m z‖ ≤ ∑ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖ := by
    rw [vdb]
    exact XS _ _
  have e7:    ∀ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖ ≤ max 1 (‖z‖ ^ m):= by
    intro k hk
    rw [norm_div, norm_pow]
    have tm: (1: ℝ) ≤ (k: ℝ) + 1:= by
      have po: (1: ℕ) ≤ k + 1:= Wt (Zk k)
      exact_mod_cast po
    have ug: ‖((k: ℂ) + 1)‖ = (k: ℝ) + 1:= by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (k + 1))
    have yj: k + 1 ≤ m:= Nat.succ_le_iff.2 (Zn.1 hk)
    have pc: ‖z‖ ^ (k + 1) ≤ max 1 (‖z‖ ^ m):= by
      have d0: 0 ≤ ‖z‖ := norm_nonneg z
      by_cases f1: ‖z‖ ≤ (1: ℝ)
      · have: ‖z‖ ^ (k + 1) ≤ 1:= by exact pow_le_one₀ d0 f1
        exact this.trans (Qh _ _)
      · have ju : (1: ℝ) ≤ ‖z‖ := Qg (QU f1)
        have: ‖z‖ ^ (k + 1) ≤ ‖z‖ ^ m:= pow_le_pow_right₀ ju yj
        exact this.trans (Qo _ _)
    calc
      ‖z‖ ^ (k + 1) / ‖((k: ℂ) + 1)‖ = ‖z‖ ^ (k + 1) / ((k: ℝ) + 1):= by simp [ug]
      _ ≤ ‖z‖ ^ (k + 1):= by
            exact Xu (QQ (norm_nonneg z) _) tm
      _ ≤ max 1 (‖z‖ ^ m):= pc
  have c8      :
      (∑ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖) ≤
        ∑ _k ∈ Finset.range m, max 1 (‖z‖ ^ m) :=
    Qt (λ k hk ↦ e7 k hk)
  have g7: ∑ _k ∈ Finset.range m, max 1 (‖z‖ ^ m) = (m: ℝ) * max 1 (‖z‖ ^ m):= by
    simp [Finset.sum_const]
  exact c4.trans (c8.trans_eq g7)
lemma vcC {z: ℂ} (hz: ‖z‖ < 1) (m: ℕ) :
    -log (1 - z) = vap m z + vaI m z:= by
  let f: ℕ → ℂ := λ k ↦ z ^ (k + 1) / ((k: ℂ) + 1)
  have fu: Summable f:= by
    simpa [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (vhH hz 0)
  have nd:= fu.sum_add_tsum_nat_add m
  rw [vfT hz, vdb, ← nd]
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
variable {z: ℂ}
theorem vgp (z: ℂ): -‖z‖ ≤ z.re :=
  Wq (Zm z)
lemma vee (u: ℂ) (n: ℕ) (hu: (1: ℝ) ≤ ‖u‖) :
    ‖(u ^ n)⁻¹‖ ≤ 1:= by
  have bo: (1: ℝ) ≤ ‖u ^ n‖ := by
    rw [Complex.norm_pow]
    exact one_le_pow₀ hu
  calc ‖(u ^ n)⁻¹‖ = ‖(1: ℂ) / u ^ n‖ := by rw [inv_eq_one_div]
    _ = 1 / ‖u ^ n‖ := by
        have su: ‖(1: ℂ)‖ = (1: ℝ):= by simpa using Complex.norm_natCast 1
        rw [Complex.norm_div, su]
    _ ≤ 1:= by simpa [one_div] using inv_le_one_of_one_le₀ bo
end Complex
end
end
section
noncomputable section
open scoped BigOperators
open Set
namespace Complex
def vae (m: ℕ) (z: ℂ): ℂ :=
  (1 - z) * exp (vap m z)
lemma vep (m: ℕ) (z: ℂ) :
    vae m z = (1 - z) * exp (vap m z):= by
  simp [vae]
@[simp]
lemma viJ (m: ℕ): vae m 0 = 1:= by
  simp [vae, vgl]
lemma vbb (m: ℕ) (z: ℂ) :
    vae m z = 0 ↔ z = 1:= by
  constructor
  · intro hz
    rw [vae] at hz
    rcases XT.mp hz with h1 | h2
    · exact (XR.mp h1).symm
    · exact absurd h2 (exp_ne_zero _)
  · rintro rfl
    simp [vae]
lemma vcH (m: ℕ) (z: ℂ) :
    vae m z ≠ 0 ↔ z ≠ 1:= by
  simpa [ne_eq] using (not_congr (vbb (m:= m) (z:= z)))
lemma vdV (m: ℕ) {z: ℂ} (hz: z ≠ 1) :
    vae m z ≠ 0 :=
  (vcH (m:= m) (z:= z)).2 hz
lemma vaB (m: ℕ) :
    Differentiable ℂ (λ z: ℂ ↦ vae m z):= by
  simpa [vae] using!
    ((XV (c:= (1: ℂ))).sub differentiable_id).mul
      (differentiable_exp.comp (vcP m))
theorem vcR (m: ℕ) {a: ℂ} (ha: a ≠ 0) :
    analyticOrderAt (λ z: ℂ ↦ vae m (z / a)) a = (1: ℕ∞):= by
  set F: ℂ → ℂ := λ z ↦ vae m (z / a)
  have hF: AnalyticAt ℂ F a:= by
    have a3: Differentiable ℂ (λ z: ℂ ↦ z / a):= by
      simp [div_eq_mul_inv]
    have d6: Differentiable ℂ F:= (vaB m).comp a3
    exact Differentiable.analyticAt (f:= F) d6 a
  let g: ℂ → ℂ := λ z ↦ (-a⁻¹) * Complex.exp (vap m (z / a))
  have hg: AnalyticAt ℂ g a:= by
    have a3: Differentiable ℂ (λ z: ℂ ↦ z / a):= by
      simp [div_eq_mul_inv]
    have ku: Differentiable ℂ (λ z: ℂ ↦ vap m (z / a)) :=
      (vcP m).comp a3
    have t1: Differentiable ℂ (λ z: ℂ ↦ Complex.exp (vap m (z / a))) :=
      (Complex.differentiable_exp).comp ku
    have ue: Differentiable ℂ g:= by
      simpa [g] using t1.const_mul (-a⁻¹ : ℂ)
    exact Differentiable.analyticAt (f:= g) ue a
  have r9: g a ≠ 0:= by
    have c3: (-a⁻¹ : ℂ) ≠ 0:= by simp [ha]
    have yy: Complex.exp (vap m (a / a)) ≠ 0 :=
      Xa (vap m (a / a))
    simpa [g] using QL c3 yy
  refine (hF.analyticOrderAt_eq_natCast (n:= 1)).2 ?_
  refine ⟨g, hg, r9, ?_⟩
  refine Qe ?_
  intro z
  have a49: (1 - z / a) = (z - a) * (-a⁻¹):= by
    have h1: (1: ℂ) = a * a⁻¹ := by simp [ha]
    simp [div_eq_mul_inv, h1]
    ring
  simp only [F, g, pow_one, smul_eq_mul]
  rw [vep]
  simp [a49, mul_assoc]
lemma vci (m: ℕ) {z: ℂ} (hz: ‖z‖ < 1) (f1: z ≠ 1) :
    vae m z = exp (-vaI m z):= by
  unfold vae
  have ok: 1 - z ≠ 0:= Qz.mpr f1.symm
  rw [← exp_log ok, ← Complex.exp_add]
  have c4:   log (1 - z) + vap m z = -vaI m z:= by
    have y1:= vcC hz m
    calc
      log (1 - z) + vap m z
          = log (1 - z) + (vap m z + vaI m z) - vaI m z:= by ring
      _ = log (1 - z) + (-log (1 - z)) - vaI m z:= by rw [y1]
      _ = -vaI m z:= by ring
  simp [c4]
theorem vbf {m: ℕ} {z: ℂ} (hz: ‖z‖ ≤ 1 / 2) :
    ‖vae m z - 1‖ ≤ 4 * ‖z‖ ^ (m + 1):= by
  by_cases hm: m = 0
  · subst hm
    have e8: ‖(1 - z) - 1‖ ≤ 4 * ‖z‖ ^ 1:= by
      have h: (1 - z) - 1 = -z:= by ring
      calc
        ‖(1 - z) - 1‖ = ‖-z‖ := by simp [h]
        _ = ‖z‖ := norm_neg z
        _ = ‖z‖ ^ 1:= by simp
        _ ≤ 4 * ‖z‖ ^ 1:= by nlinarith [QQ (norm_nonneg z) 1]
    simpa [vae] using e8
  · have u4:    ‖z‖ < 1:= Q3 hz (by norm_num)
    by_cases f1: z = 1
    · exfalso; rw [f1] at hz; norm_num at hz
    have nc: vae m z = exp (-vaI m z) :=
      vci m u4 f1
    rw [nc]
    have bz:= vcn u4 hz m
    have gj:        ‖-vaI m z‖ ≤ 1:= by
      simp only [norm_neg]
      have: ‖vaI m z‖ ≤ 1:= by
        have te: 0 < m:= Zp hm
        have h2: 2 ≤ m + 1:= by
          exact Wt (Nat.succ_le_iff.2 te)
        have a6: (‖z‖ ^ (m + 1)) ≤ (‖z‖ ^ 2):= by
          have ju : ‖z‖ ≤ 1:= by nlinarith [hz]
          have a22 : 0 ≤ ‖z‖ := norm_nonneg z
          exact pow_le_pow_of_le_one a22 ju h2
        have a1: 2 * ‖z‖ ^ (m + 1) ≤ 2 * ‖z‖ ^ 2:= by gcongr
        have y5: 2 * ‖z‖ ^ 2 ≤ 1:= by
          have d0: 0 ≤ ‖z‖ := norm_nonneg z
          have b84: ‖z‖ ^ 2 ≤ (1 / 2: ℝ) ^ 2:= pow_le_pow_left₀ d0 hz 2
          nlinarith
        exact (bz.trans a1).trans y5
      linarith
    have o1: ‖exp (-vaI m z) - 1‖ ≤ 2 * ‖-vaI m z‖ :=
      Complex.norm_exp_sub_one_le gj
    simp only [norm_neg] at o1
    calc
      ‖exp (-vaI m z) - 1‖ ≤ 2 * ‖vaI m z‖ := o1
      _ ≤ 2 * (2 * ‖z‖ ^ (m + 1)):= by gcongr
      _ = 4 * ‖z‖ ^ (m + 1):= by ring
lemma vcc (m: ℕ) (z: ℂ) :
    Real.log ‖1 - z‖ - ‖vap m z‖ ≤ Real.log ‖vae m z‖ := by
  by_cases f1: z = (1: ℂ)
  · subst f1
    simp [vae]
  set S: ℂ := vap m z
  have hS: vae m z = (1 - z) * Complex.exp S:= by
    simp [vae, S]
  have p0: 0 < ‖(1: ℂ) - z‖ :=
    Qj.mpr (Qz.mpr (Ne.symm f1))
  have b2   :
      Real.log ‖vae m z‖ = Real.log ‖1 - z‖ + S.re:= by
    have d5: ‖(1: ℂ) - z‖ ≠ 0:= QI p0
    calc
      Real.log ‖vae m z‖
          = Real.log (‖(1: ℂ) - z‖ * ‖Complex.exp S‖):= by
              simp [hS]
      _ = Real.log ‖(1: ℂ) - z‖ + Real.log ‖Complex.exp S‖ := by
            simpa using (Qu d5 (QI (by simp)))
      _ = Real.log ‖(1: ℂ) - z‖ + S.re:= by
            simp [Complex.norm_exp, XL]
      _ = Real.log ‖1 - z‖ + S.re:= by simp [sub_eq_add_neg, add_comm]
  have f4: S.re ≥ -‖S‖ := Complex.vgp S
  have: Real.log ‖vae m z‖ ≥ Real.log ‖1 - z‖ - ‖S‖ := by
    linarith [b2, f4]
  simpa [S] using this
lemma vcT {m: ℕ} {z: ℂ} (hz: ‖z‖ ≤ (1 / 2: ℝ)) :
    (-2: ℝ) * ‖z‖ ^ (m + 1) ≤ Real.log ‖vae m z‖ := by
  have u4: ‖z‖ < (1: ℝ):= Q3 hz (by norm_num)
  have f1: z ≠ (1: ℂ):= by
    intro h
    have: (1: ℝ) ≤ (1 / 2: ℝ):= by
      simpa [h] using hz
    norm_num at this
  have b8: vae m z = Complex.exp (-vaI m z) :=
    vci m u4 f1
  have b2 :
      Real.log ‖vae m z‖ = (-vaI m z).re:= by
    simp [b8, Complex.norm_exp, XL]
  have f4: (-vaI m z).re ≥ -‖vaI m z‖ := by
    simpa [norm_neg] using Complex.vgp (-vaI m z)
  have eb:= vcn u4 hz m
  have: (-vaI m z).re ≥ (-2: ℝ) * ‖z‖ ^ (m + 1):= by
    calc
      (-vaI m z).re ≥ -‖vaI m z‖ := f4
      _ ≥ (-2: ℝ) * ‖z‖ ^ (m + 1):= by
            nlinarith [eb]
  simpa [b2, mul_assoc, mul_left_comm, mul_comm] using this
end Complex
end
end
section
noncomputable section
open Filter Topology
namespace Complex
theorem vbY {a z: ℂ} (ha: a ≠ 0) (hz: z ≠ a) :
    logDeriv (λ w: ℂ ↦ vae 1 (w / a)) z =
      1 / (z - a) + 1 / a:= by
  have hE :
      (λ   w: ℂ ↦  vae 1 (w / a)) =
        λ w: ℂ ↦ (1 - w / a) * exp (w / a):= by
    ext w
    simp [vep, vdb]
  have hf: (1 - z / a) ≠ 0:= by
    intro j0
    have a3: z / a = 1:= by
      exact (XR.mp j0).symm
    exact hz ((Zr ha).1 a3)
  rw [hE,
    logDeriv_mul z hf (exp_ne_zero (z / a)) (by fun_prop) (by fun_prop)]
  have ff: logDeriv (λ w: ℂ ↦ 1 - w / a) z = 1 / (z - a):= by
    rw [logDeriv_apply]
    have j8: deriv (λ w: ℂ ↦ 1 - w / a) z = -(1 / a):= by
      simp [one_div]
    rw [j8]
    have haz: -z + a ≠ 0:= by
      simpa [sub_eq_add_neg, add_comm] using Qz.mpr (Ne.symm hz)
    field_simp [ha, Qz.mpr hz, haz]
    have a73 : a - z ≠ 0:= Qz.mpr (Ne.symm hz)
    have hza: z - a = -(a - z):= by ring
    rw [hza]
    field_simp [a73]
  have aw:     logDeriv (λ w: ℂ ↦ exp (w / a)) z = 1 / a:= by
    rw [logDeriv_apply]
    have j8: deriv (λ w: ℂ ↦ exp (w / a)) z =
        exp (z / a) * (1 / a):= by
      simp [one_div]
    rw [j8]
    field_simp [exp_ne_zero (z / a)]
  rw [ff, aw]
end Complex
end
end
section
open Filter Topology Set
namespace MeromorphicOn
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U K: Set 𝕜} {z: 𝕜}
  {E: Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
lemma vdH (f: 𝕜 → E) {U K: Set 𝕜}
    (hK: IsCompact K) (vp: K ⊆ U) :
    (K ∩ (MeromorphicOn.divisor f U).support).Finite:= by
  classical
  set D: Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have h7 :
      ∀ x ∈ K, ∃ V: Set 𝕜, V ∈ 𝓝 x ∧ Set.Finite (V ∩ D.support):= by
    intro x hxK
    rcases D.supportLocallyFiniteWithinDomain x (vp hxK) with ⟨V, hV, h8⟩
    exact ⟨V, hV, h8⟩
  choose V vh zn using h7
  rcases hK.elim_nhds_subcover' (U:= λ x hx ↦ V x hx) (hU:= λ x hx ↦ vh x hx) with
    ⟨t, ht⟩
  have d2 :
      K ∩ D.support ⊆ ⋃ x ∈ t, (V (x: 𝕜) x.2 ∩ D.support):= by
    intro y hy
    rcases hy with ⟨hyK, hyS⟩
    have wq: y ∈ ⋃ x ∈ t, V (x: 𝕜) x.2:= ht hyK
    rcases Set.mem_iUnion.1 wq with ⟨x, rp⟩
    rcases Set.mem_iUnion.1 rp with ⟨hxT, hyV⟩
    refine Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ?_⟩
    exact ⟨hxT, ⟨hyV, hyS⟩⟩
  have ys: Set.Finite (⋃ x ∈ t, (V (x: 𝕜) x.2 ∩ D.support)):= by
    classical
    refine (t.finite_toSet).biUnion ?_
    intro x hx
    simpa using (zn (x: 𝕜) x.2)
  exact ys.subset d2
end MeromorphicOn
end
section
open Set
namespace Complex.Hadamard
def vhE (f: ℂ → ℂ) (U: Set ℂ): Type :=
  Σ z: ℂ, Fin (Int.toNat (MeromorphicOn.divisor f U z))
abbrev vab (f: ℂ → ℂ) (U: Set ℂ): Type :=
  {p: vhE f U // p.1 ≠ 0}
abbrev vaa {f: ℂ → ℂ} {U: Set ℂ} (p: vab f U): ℂ :=
  p.1.1
@[simp]
lemma vao {f: ℂ → ℂ} {U: Set ℂ} (p: vab f U) :
    vaa p ≠ 0:= p.2
@[simp]
lemma vbm {f: ℂ → ℂ} {U: Set ℂ}
    (p: vab f U) :
    MeromorphicOn.divisor f U (vaa p) ≠ 0:= by
  have hn :
      Int.toNat (MeromorphicOn.divisor f U (vaa p)) ≠ 0:= by
    intro h0
    have q0: Fin 0:= by
      simpa [vaa, h0] using p.1.2
    exact Fin.elim0 q0
  intro a3
  have: Int.toNat (MeromorphicOn.divisor f U (vaa p)) = 0:= by
    simp [a3]
  exact hn this
noncomputable def vac (m: ℕ) (f: ℂ → ℂ) (U: Set ℂ) (z: ℂ): ℂ :=
  ∏' p: vab f U, vae m (z / vaa p)
@[simp]
lemma vaC (m: ℕ) (f: ℂ → ℂ) (U: Set ℂ) :
    vac m f U 0 = 1:= by
  simp [vac]
end Complex.Hadamard
end
section
namespace Complex
section UniformMul
theorem _root_.TendstoUniformlyOn.vhF {ι : Type*} {p: Filter ι} {K: Set ℂ}
    {F: ι → ℂ → ℂ} {f: ℂ → ℂ} {h: ℂ → ℂ}
    (hF: TendstoUniformlyOn F f p K) (hh: ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C) :
    TendstoUniformlyOn (λ n z ↦ h z * F n z) (λ z ↦ h z * f z) p K:= by
  intro u hu
  rcases X5.1 hu with ⟨ε, wi, hεu⟩
  rcases hh with ⟨C, hC⟩
  set C' : ℝ := max C 1
  have cl: 0 < C' := Qf (by norm_num: (0: ℝ) < 1) (Qo _ _)
  have w2 : ∀ z ∈ K, ‖h z‖ ≤ C' := λ z hz ↦ Qc (hC z hz) (Qh _ _)
  have hv: {p: ℂ × ℂ | dist p.1 p.2 < ε / C'} ∈ uniformity ℂ :=
    X5.2 ⟨ε / C', div_pos wi cl, λ _ _ o0 ↦ o0⟩
  have vx : ∀ᶠ n in p, ∀ z: ℂ, z ∈ K → dist (f z) (F n z) < ε / C' := hF _ hv
  filter_upwards [vx] with n hn z k5
  have r8 : ‖f z - F n z‖ < ε / C' := by simpa [dist_eq_norm] using hn z k5
  have a4: ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ :=
    Qb (w2 z k5) (norm_nonneg _)
  have c0: C' * ‖f z - F n z‖ < C' * (ε / C'):= Q1 r8 cl
  have a5 :
      ‖h z * f z - h z * F n z‖ = ‖h z‖ * ‖f z - F n z‖ := by
    calc
      ‖h z * f z - h z * F n z‖ = ‖h z * (f z - F n z)‖ := by simp [mul_sub]
      _ = ‖h z‖ * ‖f z - F n z‖ := by simp
  have zc:    dist (h z * f z) (h z * F n z) < ε := by
    rw [dist_eq_norm, a5]
    have a48 : ‖h z‖ * ‖f z - F n z‖ < ε := by
      calc
        ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ := a4
        _ < C' * (ε / C'):= c0
        _ = ε := by field_simp [cl.ne']
    exact a48
  exact hεu zc
end UniformMul
end Complex
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
lemma vaT {f: ℂ → ℂ} {U: Set ℂ} (B: ℝ)
    (wb: Metric.closedBall (0: ℂ) B ⊆ U) :
    Finite {p: vab f U // ‖vaa p‖ ≤ B} := by
  set D: Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hK: IsCompact (Metric.closedBall (0: ℂ) B):= isCompact_closedBall _ _
  have xh: ((Metric.closedBall (0: ℂ) B) ∩ D.support).Finite :=
    MeromorphicOn.vdH (f:= f) (U:= U)
      (K:= Metric.closedBall (0: ℂ) B) hK wb
  set pts: Set ℂ := ((Metric.closedBall (0: ℂ) B) ∩ D.support) \ {0}
  have a40: pts.Finite:= xh.sdiff
  let: Fintype pts:= a40.fintype
  let T: Type:= Σ z: pts, Fin (Int.toNat (D z.1))
  have: Finite T:= by infer_instance
  let F :
      {p: vab f U // ‖vaa p‖ ≤ B} → T:= λ p ↦
    ⟨⟨vaa p.1, by
        have j1: vaa p.1 ∈ Metric.closedBall (0: ℂ) B:= by
          simpa [Metric.mem_closedBall, dist_zero_right] using p.2
        have ke:       vaa p.1 ∈ D.support:= by
          have ie        :
              Int.toNat (MeromorphicOn.divisor f U (vaa p.1)) ≠ 0:= by
            intro h0
            have xp :
                Fin (Int.toNat (MeromorphicOn.divisor f U (vaa p.1))):= by
              simpa [D] using p.1.1.2
            have: Fin 0:= by simpa [h0] using xp
            exact Fin.elim0 this
          have b88: D (vaa p.1) ≠ 0:= by
            intro dt
            apply ie
            simp [D, dt]
          simp [D, Function.locallyFinsuppWithin.support, Function.support]
        have me: vaa p.1 ≠ 0:= vao p.1
        exact ⟨⟨j1, ke⟩, by simp [QS]⟩⟩,
      p.1.1.2⟩
  refine Finite.of_injective F ?_
  intro p q gz
  apply Subtype.ext
  apply Subtype.ext
  have h' := (Sigma.mk.inj_iff.1 gz)
  have hz: vaa p.1 = vaa q.1:= congrArg Subtype.val h'.1
  apply (Sigma.mk.inj_iff).2
  refine ⟨hz, ?_⟩
  exact h'.2
lemma vat {f: ℂ → ℂ} {U: Set ℂ} (B: ℝ)
    (wb: Metric.closedBall (0: ℂ) B ⊆ U) :
    ({p: vab f U | ‖vaa p‖ ≤ B} : Set _).Finite:= by
  let s: Set (vab f U):= {p | ‖vaa p‖ ≤ B}
  have: Finite (↥s) :=
    vaT (f:= f) (U:= U) B wb
  exact Set.toFinite s
lemma vbu {z a: ℂ} {R: ℝ}
    (hR: 0 < R) (hz: ‖z‖ ≤ R) (ha: (2 * R: ℝ) < ‖a‖) :
    ‖z / a‖ ≤ (1 / 2: ℝ):= by
  have n2: 0 < (2 * R: ℝ):= by nlinarith [hR]
  have c1: ‖a‖⁻¹ < (2 * R)⁻¹ := by
    simpa [one_div] using ZE n2 ha
  have m6: ‖z‖ * ‖a‖⁻¹ ≤ R * ‖a‖⁻¹ :=
    Qb hz (QH.2 (norm_nonneg a))
  have m5: R * ‖a‖⁻¹ < R * (2 * R)⁻¹ :=
    Q1 c1 hR
  have q1: R * (2 * R)⁻¹ = (1 / 2: ℝ):= by
    have cd: (R: ℝ) ≠ 0:= hR.ne'
    rw [show R * (2 * R)⁻¹ = R / (2 * R) by simp [div_eq_mul_inv]]
    field_simp [cd]
  have a5: ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := by
    simp [div_eq_mul_inv]
  exact Qg <| by
    calc
      ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := a5
      _ ≤ R * ‖a‖⁻¹ := m6
      _ < R * (2 * R)⁻¹ := m5
      _ = (1 / 2: ℝ):= q1
theorem vaM
    {f: ℂ → ℂ} {z: ℂ}
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (2: ℕ)))
    (hz: ∀ p: vab f (Set.univ: Set ℂ), z ≠ vaa p) :
    Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      1 / (z - vaa p) + 1 / vaa p):= by
  let R: ℝ := max ‖z‖ 1
  have hRpos: 0 < R:= Qf (by norm_num: (0: ℝ) < 1) (Qo _ _)
  have n3: ‖z‖ ≤ R:= Qh _ _
  let u: vab f (Set.univ: Set ℂ) → ℝ :=
    λ p ↦ (2 * R) * (‖vaa p‖⁻¹ ^ (2: ℕ))
  have hu: Summable u:= h_sum.mul_left (2 * R)
  refine hu.of_norm_bounded_eventually ?_
  have n6    :
      ∀ᶠ p: vab f (Set.univ: Set ℂ) in Filter.cofinite,
        (2 * R: ℝ) < ‖vaa p‖ := by
    have h8   :
        ({p: vab f (Set.univ: Set ℂ) | ‖vaa p‖ ≤
          2 * R} : Set _).Finite:= by
      have: Metric.closedBall (0: ℂ) (2 * R) ⊆ (Set.univ: Set ℂ):= by simp
      exact vat
        (f:= f) (U:= (Set.univ: Set ℂ)) (B:= 2 * R) this
    have:= h8.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have: ¬ ‖vaa p‖ ≤ 2 * R:= by simpa using hp
    exact QU this
  filter_upwards [n6] with p hp
  let a: ℂ := vaa p
  have f5: a ≠ 0:= vao p
  have ri: z - a ≠ 0:= Qz.mpr (hz p)
  have e7: 1 / (z - a) + 1 / a = z / (a * (z - a)):= by
    field_simp [f5, ri]
    ring
  have kb: ‖a‖ ≤ ‖z‖ + ‖z - a‖ := by
    have a37: ‖a‖ ≤ ‖z‖ + ‖a - z‖ := by
      have h:= Xt z (a - z)
      simpa [a, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
    simpa [norm_sub_rev] using a37
  have gd: ‖a‖ / 2 ≤ ‖z - a‖ := by
    nlinarith [kb, n3, hp]
  have a5:    ‖1 / (z - a) + 1 / a‖ ≤ (2 * R) * (‖a‖⁻¹ ^ (2: ℕ)):= by
    rw [e7, norm_div, norm_mul]
    have s1: 0 < ‖a‖ := Qj.mpr f5
    have am: 0 < ‖z - a‖ := Qj.mpr ri
    rw [div_eq_mul_inv]
    calc
      ‖z‖ * (‖a‖ * ‖z - a‖)⁻¹
          = ‖z‖ * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              field_simp [s1.ne', am.ne']
      _ ≤ R * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              gcongr
      _ ≤ R * ‖a‖⁻¹ * (2 * ‖a‖⁻¹):= by
              gcongr
              have ip: 0 < ‖a‖ / 2:= by positivity
              have c1: ‖z - a‖⁻¹ ≤ (‖a‖ / 2)⁻¹ := by
                simpa [one_div] using Qy ip gd
              have iq: (‖a‖ / 2)⁻¹ = 2 * ‖a‖⁻¹ := by field_simp [s1.ne']
              simpa [iq] using c1
      _ = (2 * R) * (‖a‖⁻¹ ^ (2: ℕ)):= by ring
  simpa [u, a] using a5
theorem vcq
    (m: ℕ) (f: ℂ → ℂ) {K: Set ℂ} (hK: IsCompact K)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn
      (λ   (p: vab f (Set.univ: Set ℂ)) (z: ℂ) ↦
        vae m (z / vaa p))
      (vac m f (Set.univ: Set ℂ)) K:= by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, s2⟩
  set R: ℝ := max R0 1
  have hRpos: 0 < R:= Qf (by norm_num: (0: ℝ) < 1) (Qo _ _)
  have be: ∀ z ∈ K, ‖z‖ ≤ R:= λ z k5 ↦ Qc (s2 z k5) (Qh _ _)
  let g: vab f (Set.univ: Set ℂ) → ℂ → ℂ :=
    λ p z ↦ vae m (z / vaa p) - 1
  let u: vab f (Set.univ: Set ℂ) → ℝ :=
    λ p ↦ (4 * R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1))
  have hu: Summable u:= h_sum.mul_left (4 * R ^ (m + 1))
  have n6    :
      ∀ᶠ p: vab f (Set.univ: Set ℂ) in Filter.cofinite,
        (2 * R: ℝ) < ‖vaa p‖ := by
    have h8   :
        ({p: vab f (Set.univ: Set ℂ) | ‖vaa p‖ ≤ 2 * R} :
            Set _).Finite:= by
      have: Metric.closedBall (0: ℂ) (2 * R) ⊆ (Set.univ: Set ℂ):= by simp
      exact vat (f:= f) (U:= (Set.univ: Set ℂ)) (B:= 2 * R) this
    have:= h8.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have: ¬ ‖vaa p‖ ≤ 2 * R:= by simpa using hp
    exact QU this
  have q4     :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p:= by
    filter_upwards [n6] with p hp z k5
    have n3: ‖z‖ ≤ R:= be z k5
    have o5: ‖z / vaa p‖ ≤ (1 / 2: ℝ):= by
      exact vbu hRpos n3 hp
    have hE :
        ‖vae m (z / vaa p) - 1‖ ≤
          4 * ‖z / vaa p‖ ^ (m + 1) :=
      vbf (m:= m) (z:= z / vaa p) o5
    have m2     :
        ‖z / vaa p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1)):= by
      have: ‖z / vaa p‖ = ‖z‖ * ‖vaa p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have: (‖z‖ * ‖vaa p‖⁻¹) ^ (m + 1) =
          ‖z‖ ^ (m + 1) * (‖vaa p‖⁻¹ ^ (m + 1)):= by
        simp [mul_pow]
      rw [this]
      have al: ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z) n3 (m + 1)
      gcongr
    dsimp [g, u]
    nlinarith [hE, m2]
  have mv: ∀ p, ContinuousOn (g p) K:= by
    intro p
    have br: Continuous (λ z: ℂ ↦ vae m z) :=
      (vaB m).continuous
    have a3: Continuous λ z: ℂ ↦ z / vaa p:= by
      simpa [div_eq_mul_inv] using! (Xb.mul Qd)
    have b4: Continuous λ z: ℂ ↦ vae m (z / vaa p) :=
      br.comp a3
    simpa only [g] using b4.continuousOn.fun_sub Qd.continuousOn
  have d3 :
      HasProdUniformlyOn (λ p z ↦ 1 + g p z) (λ z ↦ ∏' p, (1 + g p z)) K:= by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f:= g) (u:= u) (K:= K) hK hu q4 mv
  simpa [g, vac, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    using! d3
theorem vav
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (λ   (p: vab f (Set.univ: Set ℂ)) (z: ℂ) ↦
        vae m (z / vaa p))
      (vac m f (Set.univ: Set ℂ))
      (Set.univ: Set ℂ):= by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f:= λ p z ↦ vae m (z / vaa p))
      (g:= vac m f (Set.univ: Set ℂ))
      (s:= (Set.univ: Set ℂ)) isOpen_univ ?_
  intro K vp hK
  simpa using
    (vcq (m:= m) (f:= f) (K:= K) hK h_sum)
theorem vau
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (vac m f (Set.univ: Set ℂ)) (Set.univ: Set ℂ):= by
  have h7   :
      TendstoLocallyUniformlyOn
        (λ   (s: Finset (vab f (Set.univ: Set ℂ))) (z: ℂ) ↦
          ∏ p ∈ s, vae m (z / vaa p))
        (vac m f (Set.univ: Set ℂ))
        Filter.atTop (Set.univ: Set ℂ):= by
    simpa [HasProdLocallyUniformlyOn] using
      (vav (m:= m) (f:= f) h_sum)
  have hF :
      ∀ᶠ s: Finset (vab f (Set.univ: Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ
          (λ z: ℂ ↦ ∏ p ∈ s, vae m (z / vaa p))
          (Set.univ: Set ℂ):= by
    refine Qe ?_
    intro s
    have d6    :
        Differentiable ℂ
          (λ z: ℂ ↦ ∏ p ∈ s, vae m (z / vaa p)):= by
      let F: vab f (Set.univ: Set ℂ) → ℂ → ℂ :=
        λ p z ↦ vae m (z / vaa p)
      have vx  : ∀ p ∈ s, Differentiable ℂ (F p):= by
        intro p hp
        have a3:   Differentiable ℂ (λ z: ℂ ↦ z / vaa p):= by
          have: Differentiable ℂ (λ z: ℂ ↦ z * ((vaa p)⁻¹)) :=
            (differentiable_id: Differentiable ℂ (λ z: ℂ ↦ z)).mul_const
              ((vaa p)⁻¹)
          simp [div_eq_mul_inv]
        exact (vaB m).comp a3
      simpa [F] using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f:= F) (u:= s) vx)
    simpa using d6.differentiableOn
  have: (Filter.atTop: Filter (Finset (vab f (Set.univ: Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact h7.differentiableOn hF isOpen_univ
theorem vcz
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) (z: ℂ) :
    DifferentiableAt ℂ (vac m f (Set.univ: Set ℂ)) z :=
  ((vau m f h_sum) z (by simp)).differentiableAt
    (by simp)
theorem vcB
    {f: ℂ → ℂ} {z: ℂ}
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (2: ℕ)))
    (hz: ∀ p: vab f (Set.univ: Set ℂ), z ≠ vaa p)
    (kp: vac 1 f (Set.univ: Set ℂ) z ≠ 0) :
    logDeriv (vac 1 f (Set.univ: Set ℂ)) z =
      ∑' p: vab f (Set.univ: Set ℂ),
        (1 / (z - vaa p) + 1 / vaa p):= by
  let Φ : vab f (Set.univ: Set ℂ) → ℂ → ℂ :=
    λ p w ↦ vae 1 (w / vaa p)
  have hf: ∀ p, Φ p z ≠ 0:= by
    intro p
    have i6: vaa p ≠ 0:= vao p
    refine vdV 1 ?_
    intro h
    exact hz p ((Zr i6).1 h)
  have hd: ∀ p, DifferentiableOn ℂ (Φ p) (Set.univ: Set ℂ):= by
    intro p
    have a3:   Differentiable ℂ (λ w: ℂ ↦ w / vaa p):= by
      have: Differentiable ℂ (λ w: ℂ ↦ w * ((vaa p)⁻¹)) :=
        (differentiable_id: Differentiable ℂ (λ w: ℂ ↦ w)).mul_const
          ((vaa p)⁻¹)
      simp [div_eq_mul_inv]
    exact ((vaB 1).comp a3).differentiableOn
  have bk  : Summable λ p ↦ logDeriv (Φ p) z:= by
    have hm :
        Summable (λ p: vab f (Set.univ: Set ℂ) ↦
          1 / (z - vaa p) + 1 / vaa p) :=
      vaM h_sum hz
    refine hm.congr ?_
    intro p
    have i6: vaa p ≠ 0:= vao p
    simpa [Φ] using
      (Complex.vbY
        (a:= vaa p) (z:= z) i6 (hz p)).symm
  have ea: MultipliableLocallyUniformlyOn Φ (Set.univ: Set ℂ):= by
    have d3:= vav
      (m:= 1) (f:= f) h_sum
    simpa [Φ, vac] using d3.multipliableLocallyUniformlyOn
  have a43: (∏' p, Φ p z) ≠ 0:= by
    simpa [Φ, vac] using kp
  have b2: logDeriv (∏' p, Φ p ·) z = ∑' p, logDeriv (Φ p) z :=
    logDeriv_tprod_eq_tsum (s:= (Set.univ: Set ℂ)) isOpen_univ (by simp)
      hf hd bk ea a43
  calc
    logDeriv (vac 1 f (Set.univ: Set ℂ)) z
        = ∑' p, logDeriv (Φ p) z:= by
          simpa [Φ, vac] using! b2
    _ = ∑' p: vab f (Set.univ: Set ℂ),
          (1 / (z - vaa p) + 1 / vaa p):= by
          refine Z4 λ p ↦ ?_
          have i6: vaa p ≠ 0:= vao p
          simpa [Φ] using
            Complex.vbY
              (a:= vaa p) (z:= z) i6 (hz p)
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
lemma vaw {f: ℂ → ℂ} (hf: Differentiable ℂ f) (z: ℂ) :
    MeromorphicOn.divisor f (Set.univ: Set ℂ) z = (analyticOrderNatAt f z: ℤ):= by
  have ez: MeromorphicOn f (Set.univ: Set ℂ):= by
    intro w hw
    exact (Differentiable.analyticAt (f:= f) hf w).meromorphicAt
  simp only
    [Z3 ez (by simp: z ∈ (Set.univ: Set ℂ)), analyticOrderNatAt]
  have n0: AnalyticAt ℂ f z:= Differentiable.analyticAt (f:= f) hf z
  cases h: analyticOrderAt f z with
  | top =>
      simp [n0.meromorphicOrderAt_eq, h]
  | coe n =>
      simp [n0.meromorphicOrderAt_eq, h]
theorem vcl (f: ℂ → ℂ) (z₀ : ℂ) :
    ({p: vab f (Set.univ: Set ℂ) | vaa p = z₀} :
      Set _).Finite:= by
  have d2   :
      ({p: vab f (Set.univ: Set ℂ) | vaa p = z₀} : Set _)
        ⊆ ({p: vab f (Set.univ: Set ℂ) | ‖vaa p‖ ≤ ‖z₀‖} :
          Set _):= by
    intro p hp
    have: vaa p = z₀ := hp
    simp [this]
  have h8   :
      ({p: vab f (Set.univ: Set ℂ) | ‖vaa p‖ ≤ ‖z₀‖} :
        Set _).Finite:= by
    have: Metric.closedBall (0: ℂ) ‖z₀‖ ⊆ (Set.univ: Set ℂ):= by simp
    simpa using (vat (f:= f) (U:= (Set.univ: Set ℂ))
      (B:= ‖z₀‖) this)
  exact h8.subset d2
def vad (f: ℂ → ℂ) (z₀ : ℂ) :
    Finset (vab f (Set.univ: Set ℂ)) :=
  (vcl (f:= f) z₀).toFinset
@[simp]
lemma vai (f: ℂ → ℂ) (z₀ : ℂ)
    (p: vab f (Set.univ: Set ℂ)) :
    p ∈ vad (f:= f) z₀ ↔ vaa p = z₀ := by
  simp [vad]
theorem vdS
    (f: ℂ → ℂ) (z₀ : ℂ) :
    ∀ᶠ s: Finset (vab f (Set.univ: Set ℂ)) in (Filter.atTop: Filter _),
      vad (f:= f) z₀ ⊆ s:= by
  refine (Filter.eventually_atTop.2 ?_)
  refine ⟨vad (f:= f) z₀, ?_⟩
  intro s hs
  exact hs
lemma vbP (f: ℂ → ℂ) {z₀ : ℂ} (gc : z₀ ≠ 0) :
    (vad (f:= f) z₀).card =
      Int.toNat (MeromorphicOn.divisor f (Set.univ: Set ℂ) z₀):= by
  let S: Set (vab f (Set.univ: Set ℂ)):= {p | vaa p = z₀}
  have hS: S.Finite:= vcl (f:= f) z₀
  set n: ℕ := Int.toNat (MeromorphicOn.divisor f (Set.univ: Set ℂ) z₀)
  have g7:    Nat.card S = n:= by
    classical
    have: Fintype S:= hS.fintype
    let e: S ≃ Fin n :=
      { toFun:= by
          intro x
          rcases x with ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have jt: z = z₀ := by simpa [vaa] using! hp
          subst jt
          simpa [n] using q
        invFun:= by
          intro q
          refine ⟨⟨⟨z₀, ?_⟩, gc⟩, ?_⟩
          · simpa [n] using q
          · simp [S, vaa]
        left_inv:= by
          rintro ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have jt: z = z₀ := by simpa [vaa] using! hp
          subst jt
          (ext; rfl)
        right_inv:= by
          intro q
          rfl }
    have h:= Nat.card_congr (α := S) (β := Fin n) e
    simpa using (h.trans (by simp))
  have ql: S.ncard = n:= by
    simpa [Nat.card_coe_set_eq] using g7
  have hto: hS.toFinset = vad (f:= f) z₀ := by
    rfl
  have gp: S.ncard = (vad (f:= f) z₀).card:= by
    have h' : S.ncard = hS.toFinset.card:= Set.ncard_eq_toFinset_card S hS
    simpa [hto] using h'
  exact gp.symm.trans ql
lemma vaA
    {f: ℂ → ℂ} (hf: Differentiable ℂ f) {z₀ : ℂ} (gc : z₀ ≠ 0) :
    (vad (f:= f) z₀).card = analyticOrderNatAt f z₀ := by
  have a3 :
      MeromorphicOn.divisor f (Set.univ: Set ℂ) z₀ = (analyticOrderNatAt f z₀ : ℤ) :=
    vaw (f:= f) hf z₀
  have sb: Int.toNat (MeromorphicOn.divisor f (Set.univ: Set ℂ) z₀) =
    analyticOrderNatAt f z₀ := by
    simp [a3]
  exact (vbP (f:= f) (z₀ := z₀) gc).trans sb
lemma vcf
    {f: ℂ → ℂ} (z₀ : ℂ) (p: vab f (Set.univ: Set ℂ)) :
    p ∉ vad (f:= f) z₀ ↔ vaa p ≠ z₀ := by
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
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (p: vab f (Set.univ: Set ℂ)) (z: ℂ): ℂ := by
  classical
  exact if p ∈ vad (f:= f) z₀ then (1: ℂ)
    else vae m (z / vaa p)
@[simp]
theorem vbF
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (p: vab f (Set.univ: Set ℂ)) (z: ℂ)
    (hp: p ∈ vad (f:= f) z₀) :
    vam m f z₀ p z = 1:= by
  classical
  simp [vam, hp]
@[simp]
theorem vaV
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (p: vab f (Set.univ: Set ℂ)) (z: ℂ)
    (hp: p ∉ vad (f:= f) z₀) :
    vam m f z₀ p z =
      vae m (z / vaa p):= by
  classical
  simp [vam, hp]
lemma vfa
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (p: vab f (Set.univ: Set ℂ)) (z: ℂ) :
    vam m f z₀ p z =
      if vaa p = z₀ then (1: ℂ)
      else vae m (z / vaa p):= by
  classical
  by_cases h: vaa p = z₀
  · have hp: p ∈ vad (f:= f) z₀ := by
      simpa [vai] using h
    simp [vbF, hp, h]
  · have hp: p ∉ vad (f:= f) z₀ := by
      intro s5
      exact h ((vai f z₀ p).1 s5)
    simp [vaV, hp, h]
noncomputable def vag (m: ℕ) (f: ℂ → ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ))) (z: ℂ): ℂ :=
  ∏ p ∈ s, vae m (z / vaa p)
theorem vax (m: ℕ) {f: ℂ → ℂ}
    (p: vab f (Set.univ: Set ℂ)) :
    Differentiable ℂ (λ z: ℂ ↦ vae m (z / vaa p)):= by
  have a3: Differentiable ℂ (λ z: ℂ ↦ z / vaa p):= by
    simp [div_eq_mul_inv]
  exact (vaB m).comp a3
theorem vbM (m: ℕ) (f: ℂ → ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ))) :
    Differentiable ℂ (vag m f s):= by
  let Φ : vab f (Set.univ: Set ℂ) → ℂ → ℂ :=
    λ p z ↦ vae m (z / vaa p)
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p):= by
    intro p _hp
    exact vax m p
  simpa [vag, Φ] using!
    (Differentiable.fun_finsetProd (𝕜 := ℂ) (f:= Φ) (u:= s) hΦ)
theorem vbo (m: ℕ) (f: ℂ → ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ))) (z₀ : ℂ) :
    AnalyticAt ℂ (vag m f s) z₀ :=
  (vbM m f s).analyticAt z₀
noncomputable def vah
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ))) (z: ℂ): ℂ :=
  ∏ p ∈ s, vam m f z₀ p z
@[simp]
lemma vdQ
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ))) (z: ℂ) :
    vah m f z₀ s z =
      ∏ p ∈ s, if vaa p = z₀ then (1: ℂ)
        else vae m (z / vaa p):= by
  simp [vah, vam,
    vai]
theorem vct
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ))) :
    Differentiable ℂ (vah m f z₀ s):= by
  let Φ : vab f (Set.univ: Set ℂ) → ℂ → ℂ :=
    λ p z ↦ vam m f z₀ p z
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p):= by
    intro p _hp
    by_cases y6: p ∈ vad (f:= f) z₀
    · have rc: Φ p = λ _ ↦ (1: ℂ):= by
        ext z
        simp only [Φ, vbF m f z₀ p z y6]
      rw [rc]
      exact XV (1: ℂ)
    · have rc: Φ p = λ z ↦ vae m (z / vaa p):= by
        ext z
        simp only [Φ, vaV m f z₀ p z y6]
      rw [rc]
      exact vax m p
  have b8: (λ z: ℂ ↦ ∏ p ∈ s, Φ p z) =
      vah m f z₀ s:= by
    ext z
    simp [Φ, vah]
  have: Differentiable ℂ (λ z: ℂ ↦ ∏ p ∈ s, Φ p z):= by
    simpa using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f:= Φ) (u:= s) hΦ)
  simpa [b8] using this
noncomputable def vaf
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ) (z: ℂ): ℂ :=
  ∏' p: vab f (Set.univ: Set ℂ), vam m f z₀ p z
theorem vbz
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ) {K: Set ℂ} (hK: IsCompact K)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn (λ (p: vab f (Set.univ: Set ℂ)) (z: ℂ) ↦
        vam m f z₀ p z) (vaf m f z₀)
      K:= by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, s2⟩
  set R: ℝ := max R0 1
  have hRpos: 0 < R:= Qf (by norm_num: (0: ℝ) < 1) (Qo _ _)
  have be: ∀ z ∈ K, ‖z‖ ≤ R:= λ z k5 ↦ Qc (s2 z k5) (Qh _ _)
  let term: vab f (Set.univ: Set ℂ) → ℂ → ℂ := λ p z ↦
    vam m f z₀ p z
  let g: vab f (Set.univ: Set ℂ) → ℂ → ℂ := λ p z ↦ term p z - 1
  let u: vab f (Set.univ: Set ℂ) → ℝ :=
    λ p ↦ (4 * R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1))
  have hu: Summable u:= h_sum.mul_left (4 * R ^ (m + 1))
  have n6    :
      ∀ᶠ p: vab f (Set.univ: Set ℂ) in Filter.cofinite,
        (2 * R: ℝ) < ‖vaa p‖ := by
    have h8   :
        ({p: vab f (Set.univ: Set ℂ) | ‖vaa p‖ ≤ 2 * R} :
          Set _).Finite:= by
      have: Metric.closedBall (0: ℂ) (2 * R) ⊆ (Set.univ: Set ℂ):= by simp
      exact vat (f:= f) (U:= (Set.univ: Set ℂ)) (B:= 2 * R) this
    have:= h8.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have: ¬ ‖vaa p‖ ≤ 2 * R:= by simpa using hp
    exact QU this
  have q4     :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p:= by
    filter_upwards [n6] with p hp z k5
    by_cases y6: p ∈ vad (f:= f) z₀
    · have j3: vaa p = z₀ :=
        (vai (f:= f) (z₀ := z₀) p).1 y6
      have i2: 0 ≤ u p:= by
        dsimp [u]
        refine Qm ?_ ?_
        · nlinarith [QQ (show 0 ≤ R from Qg hRpos) (m + 1)]
        · exact QQ (QH.2 (norm_nonneg _)) (m + 1)
      simp [g, term, vam, j3, i2, sub_eq_add_neg]
    · have n3:   ‖z‖ ≤ R:= be     z k5
      have o5:     ‖z / vaa p‖ ≤ (1 / 2: ℝ):= by
        have n2: 0 < (2 * R: ℝ):= by nlinarith [hRpos]
        have c1: ‖vaa p‖⁻¹ < (2 * R)⁻¹ := by
          simpa [one_div] using (ZE n2 hp)
        have m6: ‖z‖ * ‖vaa p‖⁻¹ ≤ R * ‖vaa p‖⁻¹ := by
          refine Qb n3 ?_
          exact QH.2 (norm_nonneg _)
        have m5: R * ‖vaa p‖⁻¹ < R * (2 * R)⁻¹ :=
          Q1 c1 hRpos
        have c0: ‖z‖ * ‖vaa p‖⁻¹ < R * (2 * R)⁻¹ :=
          Q3 m6 m5
        have q1: R * (2 * R)⁻¹ = (1 / 2: ℝ):= by
          have cd: (R: ℝ) ≠ 0:= hRpos.ne'
          have: R * (2 * R)⁻¹ = R / (2 * R):= by simp [div_eq_mul_inv]
          rw [this]
          field_simp [cd]
        have a5: ‖z / vaa p‖ = ‖z‖ * ‖vaa p‖⁻¹ := by
          simp [div_eq_mul_inv]
        have js: ‖z / vaa p‖ < (1 / 2: ℝ):= by
          calc
            ‖z / vaa p‖ = ‖z‖ * ‖vaa p‖⁻¹ := a5
            _ < R * (2 * R)⁻¹ := c0
            _ = (1 / 2: ℝ):= q1
        exact Qg js
      have hE: ‖vae m (z / vaa p) - 1‖ ≤
            4 * ‖z / vaa p‖ ^ (m + 1) :=
        vbf (m:= m) (z:= z / vaa p) o5
      have m2:     ‖z / vaa p‖ ^ (m + 1) ≤
            (R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1)):= by
        have: ‖z / vaa p‖ = ‖z‖ * ‖vaa p‖⁻¹ := by
          simp [div_eq_mul_inv]
        rw [this]
        have: (‖z‖ * ‖vaa p‖⁻¹) ^ (m + 1) =
            ‖z‖ ^ (m + 1) * (‖vaa p‖⁻¹ ^ (m + 1)):= by
          simp [mul_pow]
        rw [this]
        have al: ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
          pow_le_pow_left₀ (norm_nonneg z) n3 (m + 1)
        gcongr
      dsimp [g, term, u]
      simp [vam, y6] at *
      nlinarith [hE, m2]
  have mv:   ∀ p, ContinuousOn (g p) K:= by
    intro p
    by_cases y6: p ∈ vad (f:= f) z₀
    · have j3: vaa p = z₀ :=
        (vai (f:= f) (z₀ := z₀) p).1 y6
      simpa [g, term, vam, j3, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm] using
        (continuousOn_const: ContinuousOn (λ _: ℂ ↦ (0: ℂ)) K)
    · have ru: vaa p ≠ z₀ :=
        (vcf (f:= f) z₀ p).1 y6
      have br: Continuous (λ z: ℂ ↦ vae m z) :=
        (vaB m).continuous
      have a3: Continuous λ z: ℂ ↦ z / vaa p:= by
        simpa [div_eq_mul_inv] using! (Xb.mul Qd)
      have b4: Continuous λ z: ℂ ↦ vae m (z / vaa p) :=
        br.comp a3
      have: ContinuousOn (λ z: ℂ ↦ vae m (z / vaa p) - 1) K :=
        (b4.continuousOn.sub Qd.continuousOn)
      simpa [g, term, vam, vai, ru] using this
  have d3 :
      HasProdUniformlyOn (λ p z ↦ 1 + g p z) (λ z ↦ ∏' p, (1 + g p z)) K:= by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f:= g) (u:= u) (K:= K) hK hu q4 mv
  have e7 :
      HasProdUniformlyOn (λ p z ↦ term p z) (λ z ↦ ∏' p, term p z) K:= by
    simpa [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using d3
  refine e7.congr_right ?_
  intro z hz
  simp [term, vaf, vam]
theorem vbq
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (λ   (p: vab f (Set.univ: Set ℂ)) (z: ℂ) ↦
        vam m f z₀ p z)
      (vaf m f z₀)
      (Set.univ: Set ℂ):= by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f:= λ p z ↦ vam m f z₀ p z)
      (g:= vaf m f z₀) (s:= (Set.univ: Set ℂ))
      isOpen_univ ?_
  intro K vp hK
  simpa using
    (vbz (m:= m) (f:= f) (z₀ := z₀)
      (K:= K) hK h_sum)
theorem vaK
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (λ   s: Finset (vab f (Set.univ: Set ℂ)) ↦
        vah m f z₀ s)
      (vaf m f z₀)
      Filter.atTop
      (Set.univ: Set ℂ):= by
  have d3    :
      HasProdLocallyUniformlyOn
        (λ   (p: vab f (Set.univ: Set ℂ)) (z: ℂ) ↦
          vam m f z₀ p z)
        (vaf m f z₀)
        (Set.univ: Set ℂ) :=
    vbq (m:= m) (f:= f)
      (z₀ := z₀) h_sum
  have h :
      TendstoLocallyUniformlyOn
        (λ   (s: Finset (vab f (Set.univ: Set ℂ))) (z: ℂ) ↦
          ∏ p ∈ s,
            if vaa p = z₀ then (1: ℂ)
            else vae m (z / vaa p))
        (vaf m f z₀)
        Filter.atTop
        (Set.univ: Set ℂ):= by
    simpa [HasProdLocallyUniformlyOn, vam, vai]
      using d3
  refine h.congr (G:= λ s z ↦ vah m f z₀ s z) ?_
  intro s z hz
  simp [vdQ]
theorem vaW
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (vaf m f z₀) (Set.univ: Set ℂ):= by
  have h7   :
      TendstoLocallyUniformlyOn
        (λ   s: Finset (vab f (Set.univ: Set ℂ)) ↦
          vah m f z₀ s)
        (vaf m f z₀)
        Filter.atTop
        (Set.univ: Set ℂ) :=
    vaK (m:= m) (f:= f)
      (z₀ := z₀) h_sum
  have hF :
      ∀ᶠ s: Finset (vab f (Set.univ: Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ (vah m f z₀ s) (Set.univ: Set ℂ):= by
    refine Qe ?_
    intro s
    exact (vct m f z₀ s).differentiableOn
  have: (Filter.atTop: Filter (Finset (vab f (Set.univ: Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact h7.differentiableOn hF isOpen_univ
lemma vbH
    (m: ℕ) (f: ℂ → ℂ) (z₀ z: ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ)))
    (hs: vad (f:= f) z₀ ⊆ s) :
    vag m f s z =
      vag m f (vad (f:= f) z₀) z *
        vah m f z₀ s z:= by
  classical
  let fiber: Finset (vab f (Set.univ: Set ℂ)) :=
    vad (f:= f) z₀
  let P: vab f (Set.univ: Set ℂ) → Prop:= λ p ↦ p ∈ fiber
  let term: vab f (Set.univ: Set ℂ) → ℂ :=
    λ p ↦ vae m (z / vaa p)
  have dl: s.filter P = fiber:= by
    ext p
    constructor
    · intro hp
      exact (QC.mp hp).2
    · intro hp
      exact QC.mpr ⟨hs hp, hp⟩
  have d7 :
      (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) = ∏ p ∈ s, term p:= by
    simpa [term] using
      (Finset.prod_filter_mul_prod_filter_not (s:= s) (p:= P) (f:= term))
  have hP: (∏ p ∈ s with P p, term p) = vag m f fiber z:= by
    have hg: ∀ x ∈ s \ fiber, (if x ∈ fiber then term x else (1: ℂ)) = 1:= by
      intro x hx
      have ws: x ∉ fiber:= (Finset.mem_sdiff.mp hx).2
      simp [ws]
    have hfg :
        ∀ x ∈ fiber, term x = (if x ∈ fiber then term x else (1: ℂ)):= by
      intro x hx
      simp [hx]
    have d2:= (Finset.prod_subset_one_on_sdiff (s₁ := fiber) (s₂ := s)
        (f:= term) (g:= λ x ↦ if x ∈ fiber then term x else (1: ℂ)) hs hg hfg)
    simpa [vag, term, P, fiber, Finset.prod_filter] using d2.symm
  have xu: (∏ p ∈ s with ¬ P p, term p) = vah m f z₀ s z:= by
    simp [vah, vam, term, P, fiber,
      Finset.prod_filter, vai]
  have ov : ∏ p ∈ s, term p = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) :=
    d7.symm
  calc
    vag m f s z
        = ∏ p ∈ s, term p:= by simp [vag, term]
    _ = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p):= ov
    _ = vag m f fiber z * vah m f z₀ s z:= by
      simp [hP, xu, fiber]
end Complex.Hadamard
end
section
noncomputable section
open Complex Filter Function Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem vbl
    (m: ℕ) (f: ℂ → ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ))) (z₀ : ℂ) :
    analyticOrderAt (λ z: ℂ ↦ ∏ p ∈ s, vae m (z / vaa p))
        z₀ = ((s.filter (λ p ↦ vaa p = z₀)).card: ℕ∞):= by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [analyticOrderAt_eq_zero]
  · intro p s hp hs
    by_cases b8: vaa p = z₀
    · have i6:  vaa p ≠ 0:= p.property
      have q7 :
          AnalyticAt ℂ (λ z: ℂ ↦ vae m (z / vaa p)) z₀ := by
        exact (vax m p).analyticAt z₀
      have t8: AnalyticAt ℂ (λ z: ℂ ↦ ∏ q ∈ s, vae m
          (z / vaa q)) z₀ := by
        simpa [vag] using! vbo m f s z₀
      let fac: ℂ → ℂ := λ z: ℂ ↦ vae m (z / vaa p)
      let rest: ℂ → ℂ := λ z: ℂ ↦ ∏ q ∈ s, vae m (z / vaa q)
      have a1   :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) q7 t8)
      have g7    :
          (Finset.filter (λ q ↦ vaa q = z₀) (insert p s)).card =
            (Finset.filter (λ q ↦ vaa q = z₀) s).card + 1:= by
        simp [b8, hp, XX]
      have f3: analyticOrderAt fac z₀ = (1: ℕ∞):= by
        simpa [fac, b8] using
          (vcR (m:= m) (a:= vaa p) i6)
      have xe: analyticOrderAt rest z₀ = ((s.filter
          (λ q ↦ vaa q = z₀)).card: ℕ∞):= by
        simpa [rest] using hs
      have p4     :
          (λ   z: ℂ ↦  ∏ q ∈ insert p s, vae m (z / vaa q))
            =ᶠ[𝓝 z₀] (fac * rest):= by
        refine Qe ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (λ z: ℂ ↦ ∏ q ∈ insert p s, vae m
            (z / vaa q)) z₀ = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr p4)
        _ = analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := a1
        _ = (1: ℕ∞) + ((s.filter (λ q ↦ vaa q = z₀)).card: ℕ∞):= by
              simp [f3, xe]
        _ = (((insert p s).filter (λ q ↦ vaa q = z₀)).card: ℕ∞):= by
              simp [g7, Nat.add_comm]
    · have q7      :
          AnalyticAt ℂ (λ z: ℂ ↦ vae m (z / vaa p)) z₀ := by
        exact (vax m p).analyticAt z₀
      have yu:    analyticOrderAt (λ z: ℂ ↦ vae m
          (z / vaa p)) z₀ = 0:= by
        have i6: vaa p ≠ 0:= p.property
        have j3:   vae m (z₀ / vaa p) ≠ 0:= by
          have: (z₀ / vaa p) ≠ 1:= by
            intro h1
            have: z₀ = vaa p:= by
              have: z₀ = (z₀ / vaa p) * (vaa p):= by
                simp [div_eq_mul_inv]
              simpa [h1, div_eq_mul_inv, i6] using this
            exact b8 (this.symm)
          exact (vcH m (z₀ / vaa p)).2 this
        simpa using (q7.analyticOrderAt_eq_zero).2 (by simpa using j3)
      have g7    :
          (Finset.filter (λ q ↦ vaa q = z₀) (insert p s)).card =
            (Finset.filter (λ q ↦ vaa q = z₀) s).card:= by
        simp [b8, XX]
      have t8: AnalyticAt ℂ (λ z: ℂ ↦ ∏ q ∈ s, vae m
          (z / vaa q)) z₀ := by
        simpa [vag] using! vbo m f s z₀
      let fac: ℂ → ℂ := λ z: ℂ ↦ vae m (z / vaa p)
      let rest: ℂ → ℂ := λ z: ℂ ↦ ∏ q ∈ s, vae m (z / vaa q)
      have a1   :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) q7 t8)
      have p4     :
          (λ   z: ℂ ↦  ∏ q ∈ insert p s, vae m (z / vaa q))
            =ᶠ[𝓝 z₀] (fac * rest):= by
        refine Qe ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (λ z: ℂ ↦ ∏ q ∈ insert p s, vae m
        (z / vaa q)) z₀
            = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr p4)
        _ = analyticOrderAt rest z₀ := by
              calc
                analyticOrderAt (fac * rest) z₀ = analyticOrderAt fac z₀ +
                    analyticOrderAt rest z₀ := a1
                _ = analyticOrderAt rest z₀ := by
                      have ua : analyticOrderAt fac z₀ = 0:= by
                        simpa [fac] using yu
                      simp [ua]
        _ = ((s.filter (λ q ↦ vaa q = z₀)).card: ℕ∞):= by
              simpa [rest] using hs
        _ = (((insert p s).filter (λ q ↦ vaa q = z₀)).card: ℕ∞):= by
              simpa using congrArg (λ n: ℕ ↦ (n: ℕ∞)) g7.symm
theorem vbO
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ)))
    (hs: vad (f:= f) z₀ ⊆ s) :
    analyticOrderAt
        (λ z: ℂ ↦ ∏ p ∈ s, vae m (z / vaa p))
        z₀ = ((vad (f:= f) z₀).card: ℕ∞):= by
  have h :=
    vbl
      (m:= m) (f:= f) (s:= s) (z₀ := z₀)
  have dl      :
      s.filter (λ p ↦ vaa p = z₀) =
        vad (f:= f) z₀ := by
    ext p
    constructor
    · intro ic
      have oa: vaa p = z₀ := (QC.mp ic).2
      simpa [vai] using oa
    · intro kx
      have oa: vaa p = z₀ :=
        (vai (f:= f) (z₀ := z₀) p).1 kx
      have sn: p ∈ s:= hs (by simpa [vai] using oa)
      exact QC.2 ⟨sn, oa⟩
  simpa [dl] using h
theorem vbt
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (s: Finset (vab f (Set.univ: Set ℂ)))
    (hs: vad (f:= f) z₀ ⊆ s) :
    ∃ g: ℂ → ℂ,
      AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
        (λ   z: ℂ ↦  ∏ p ∈ s, vae m (z / vaa p))
          =ᶠ[𝓝 z₀]
          λ z: ℂ ↦ (z - z₀) ^ (vad (f:= f) z₀).card • g z:= by
  let F: ℂ → ℂ := λ z: ℂ ↦ ∏ p ∈ s, vae m (z / vaa p)
  have vw: AnalyticAt ℂ F z₀ := by
    simpa [F, vag] using! vbo m f s z₀
  have vm     :
      analyticOrderAt F z₀ =
        ((vad (f:= f) z₀).card: ℕ∞):= by
    simpa [F] using
      (vbO (m:= m)
      (f:= f) (z₀ := z₀) (s:= s) hs)
  refine (vw.analyticOrderAt_eq_natCast (n:= (vad
    (f:= f) z₀).card)).1 ?_
  simp [vm]
end Complex.Hadamard
end
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem vbU
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (λ s: Finset (vab f (Set.univ: Set ℂ)) ↦ vag m f s)
      (vac m f (Set.univ: Set ℂ))
      Filter.atTop
      (Set.univ: Set ℂ):= by
  have d3    :
      HasProdLocallyUniformlyOn
        (λ   (p: vab f (Set.univ: Set ℂ)) (z: ℂ) ↦
          vae m (z / vaa p))
        (vac m f (Set.univ: Set ℂ))
        (Set.univ: Set ℂ) :=
    vav (m:= m) (f:= f) h_sum
  simpa [HasProdLocallyUniformlyOn, vag] using! d3
theorem vbS
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k: ℕ) {K: Set ℂ} (hK: IsCompact K) (vo: ∀ z ∈ K, z ≠ z₀) :
    TendstoUniformlyOn
      (λ s z ↦ (vag m f s z) / (z - z₀) ^ k)
      (λ z ↦ (vac m f (Set.univ: Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop: Filter (Finset (vab f (Set.univ: Set ℂ))))
      K:= by
  have h7   :
      TendstoLocallyUniformlyOn
        (λ s: Finset (vab f (Set.univ: Set ℂ)) ↦ vag m f s)
        (vac m f (Set.univ: Set ℂ))
        Filter.atTop
        K :=
    (vbU (m:= m) (f:= f) h_sum).mono
      (by intro z hz; simp)
  have wv    :
      TendstoUniformlyOn
        (λ s: Finset (vab f (Set.univ: Set ℂ)) ↦ vag m f s)
        (vac m f (Set.univ: Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 h7
  let h: ℂ → ℂ := λ z ↦ ((z - z₀) ^ k)⁻¹
  have hh: ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C:= by
    have b4: ContinuousOn h K:= by
      have a6: ContinuousOn (λ z: ℂ ↦ (z - z₀) ^ k) K:= by
        fun_prop
      refine a6.inv₀ ?_
      intro z hz
      have d0: z - z₀ ≠ 0:= Qz.mpr (vo z hz)
      exact Zh k d0
    have zv: IsCompact (h '' K):= hK.image_of_continuousOn b4
    rcases (isBounded_iff_forall_norm_le.1 zv.isBounded) with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro z hz
    exact hC (h z) ⟨z, hz, rfl⟩
  have rx     :=
    (TendstoUniformlyOn.vhF (p:= (Filter.atTop: Filter (Finset (vab f
    (Set.univ: Set ℂ)))))
        (K:= K)
        (F:= λ s z ↦ vag m f s z)
        (f:= λ z ↦ vac m f (Set.univ: Set ℂ) z)
        (h:= h)
        wv hh)
  simpa [h, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using rx
theorem vaN
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k: ℕ) :
    TendstoLocallyUniformlyOn
      (λ s z ↦ (vag m f s z) / (z - z₀) ^ k)
      (λ z ↦ (vac m f (Set.univ: Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop: Filter (Finset (vab f (Set.univ: Set ℂ))))
      ((Set.univ: Set ℂ) \ {z₀}):= by
  have u9: IsOpen ((Set.univ: Set ℂ) \ {z₀}):= by
    have ki: ((Set.univ: Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z
      simp
    simp [ki]
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact u9).2 ?_
  intro K zu hK
  have vo: ∀ z ∈ K, z ≠ z₀ := by
    intro z k5
    have: z ∈ (Set.univ: Set ℂ) \ {z₀} := zu k5
    exact by simpa [Set.mem_sdiff, QS] using this.2
  exact vbS
    (m:= m) (f:= f) h_sum (z₀ := z₀) (k:= k) (hK:= hK) vo
open Filter
theorem vba
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ ε > 0, ∃ u: ℂ → ℂ, AnalyticAt ℂ u z₀ ∧
      u z₀ ≠ 0 ∧
        ∀ z: ℂ, z ∈ Metric.ball z₀ ε → z ≠ z₀ →
          (vac m f (Set.univ: Set ℂ) z) /
              (z - z₀) ^ (vad (f:= f) z₀).card =
            (vaf m f z₀ z) * u z:= by
  let fiber: Finset (vab f (Set.univ: Set ℂ)) :=
    vad (f:= f) z₀
  have mr:   ∃ u: ℂ → ℂ, AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧
          (λ   z: ℂ ↦  vag m f fiber z) =ᶠ[𝓝 z₀]
            λ z: ℂ ↦ (z - z₀) ^ fiber.card • u z:= by
    simpa [fiber, vag] using
      (vbt (m:= m) (f:= f) (z₀ := z₀)
        (s:= fiber) (by rfl: fiber ⊆ fiber))
  rcases mr with ⟨u, gk, i2, a25⟩
  have s5: {z: ℂ | vag m f fiber z =
      (z - z₀) ^ fiber.card • u z} ∈ 𝓝 z₀ := a25
  rcases ZZ.1 s5 with ⟨ε, hε, j1⟩
  refine ⟨ε, hε, u, gk, i2, ?_⟩
  have hq :
      TendstoLocallyUniformlyOn (λ s z ↦ (vag m f s z) / (z - z₀) ^ fiber.card)
        (λ z ↦ (vac m f (Set.univ: Set ℂ) z) / (z - z₀) ^ fiber.card)
        (Filter.atTop: Filter (Finset (vab f (Set.univ: Set ℂ))))
        ((Set.univ: Set ℂ) \ {z₀}) :=
    vaN
      (m:= m) (f:= f) (h_sum:= h_sum) (z₀ := z₀) (k:= fiber.card)
  have zi    :
      TendstoLocallyUniformlyOn
        (λ   s: Finset (vab f (Set.univ: Set ℂ)) ↦
          vah m f z₀ s)
        (vaf m f z₀)
        Filter.atTop
        (Set.univ: Set ℂ) :=
    vaK (m:= m) (f:= f)
    (z₀ := z₀) h_sum
  intro z hz w4
  have m3 : z ∈ ((Set.univ: Set ℂ) \ {z₀}):= by
    refine ⟨by simp, ?_⟩
    simpa [QS] using w4
  have hF: Tendsto (λ s: Finset (vab f (Set.univ: Set ℂ)) ↦
          (vag m f s z) / (z - z₀) ^ fiber.card) (Filter.atTop: Filter _)
        (𝓝 ((vac m f (Set.univ: Set ℂ) z) / (z - z₀) ^ fiber.card)) :=
    hq.tendsto_at m3
  have vt:  Tendsto  (λ s: Finset (vab f (Set.univ: Set ℂ)) ↦
          vah m f z₀ s z) (Filter.atTop: Filter _)
        (𝓝 (vaf m f z₀ z)) :=
    zi.tendsto_at (by simp: z ∈ (Set.univ: Set ℂ))
  have hG: Tendsto (λ s: Finset (vab f (Set.univ: Set ℂ)) ↦
          (vah m f z₀ s z) * u z) (Filter.atTop: Filter _)
        (𝓝 ((vaf m f z₀ z) * u z)) :=
    (vt.mul QP)
  have d2: ∀ᶠ s: Finset (vab f (Set.univ: Set ℂ)) in (Filter.atTop: Filter _),
      fiber ⊆ s:= vdS (f:= f) z₀
  have x8             :
      ∀ᶠ s: Finset (vab f (Set.univ: Set ℂ)) in (Filter.atTop: Filter _),
        (vag m f s z) / (z - z₀) ^ fiber.card
          = (vah m f z₀ s z) * u z:= by
    filter_upwards [d2] with s hs
    have d7     :
        vag m f s z =
          vag m f fiber z * vah m f z₀ s z:= by
      simpa [fiber] using
        (vbH (m:= m) (f:= f) (z₀ := z₀)
          (z:= z) (s:= s) hs)
    have yt :
        vag m f fiber z = (z - z₀) ^ fiber.card • u z:= by
      exact j1 hz
    have i9: (z - z₀) ^ fiber.card ≠ 0 :=
      Zh _ (Qz.mpr w4)
    set a: ℂ := (z - z₀) ^ fiber.card
    have ha: a ≠ 0:= by simpa [a] using i9
    set c: ℂ := vah m f z₀ s z with hc
    rw [d7, yt, smul_eq_mul]
    calc
      ((a * u z) * c) / a
          = (a * (u z * c)) / a:= by simp [mul_assoc]
      _ = u z * c:= by
            simpa [mul_assoc] using (mul_div_cancel_left₀ (u z * c) ha)
      _ = c * u z:= by ac_rfl
      _ = (vah m f z₀ s z) * u z:= by
            simp [c]
  have vu  :
      Tendsto
        (λ   s: Finset (vab f (Set.univ: Set ℂ)) ↦
          (vag m f s z) / (z - z₀) ^ fiber.card)
        (Filter.atTop: Filter _)
        (𝓝 ((vaf m f z₀ z) * u z)):= by
    have a66  :
        ∀ᶠ s: Finset (vab f (Set.univ: Set ℂ)) in (Filter.atTop: Filter _),
          (vah m f z₀ s z) * u z
            = (vag m f s z) / (z - z₀) ^ fiber.card:= by
      filter_upwards [x8] with s hs
      exact hs.symm
    exact (hG.congr' a66)
  exact ZY hF vu
theorem vbw
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ): ∃ r > 0, BddAbove (norm ∘ (λ z: ℂ ↦
      (vac m f (Set.univ: Set ℂ) z) /
        (z - z₀) ^ (vad (f:= f) z₀).card) ''
      ((Metric.ball z₀ r) \ {z₀})):= by
  rcases vba (m:= m) (f:= f) (h_sum:= h_sum)
    (z₀ := z₀) with ⟨ε, hε, u, gk, i2, b8⟩
  have huC: ContinuousAt u z₀ := gk.continuousAt
  have kq: {z: ℂ | ‖u z - u z₀‖ < 1} ∈ 𝓝 z₀ := by
    have: u ⁻¹' Metric.ball (u z₀) (1: ℝ) ∈ 𝓝 z₀ :=
      huC.preimage_mem_nhds (QW (u z₀) (by norm_num))
    simpa [Metric.ball, dist_eq_norm, Set.preimage] using this
  rcases ZZ.1 kq with ⟨r0, a7, sm⟩
  set r: ℝ := min (ε / 2) r0
  have hrpos: 0 < r:= XH (by nlinarith [hε]) a7
  have oy : r < ε := Q3 (ZU _ _) (by nlinarith [hε])
  have or:      ∀ z ∈ Metric.ball z₀ r, ‖u z‖ ≤ ‖u z₀‖ + 1:= by
    intro z hz
    have d0: z ∈ Metric.ball z₀ r0:= by
      have: r ≤ r0:= ZK _ _
      exact XC this hz
    have d6: ‖u z - u z₀‖ < 1:= sm d0
    have kb: ‖u z‖ ≤ ‖u z - u z₀‖ + ‖u z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using
        (Xt (u z - u z₀) (u z₀))
    have: ‖u z‖ ≤ 1 + ‖u z₀‖ := Qc kb (by nlinarith [Qg d6])
    nlinarith [this]
  have uf :
      DifferentiableOn ℂ (vaf m f z₀) (Set.univ: Set ℂ) :=
    vaW (m:= m) (f:= f) (z₀ := z₀) h_sum
  have uq: ContinuousOn (vaf m f z₀) (Metric.closedBall z₀ r) :=
    (uf.continuousOn).mono (by intro z hz; simp)
  have hK: IsCompact (Metric.closedBall z₀ r):= isCompact_closedBall _ _
  rcases (isBounded_iff_forall_norm_le.1 (hK.image_of_continuousOn uq).isBounded) with ⟨C, hC⟩
  refine ⟨r, hrpos, ⟨C * (‖u z₀‖ + 1), ?_⟩⟩
  rintro _ ⟨z, wl, rfl⟩
  rcases wl with ⟨rf, w4⟩
  have ol : z ∈ Metric.ball z₀ ε := XC oy.le rf
  have wp: z ≠ z₀ := by simpa [QS] using w4
  have hq :
      (vac m f (Set.univ: Set ℂ) z) /
          (z - z₀) ^ (vad (f:= f) z₀).card
        = vaf m f z₀ z * u z :=
    b8 z ol wp
  have hCz: ‖vaf m f z₀ z‖ ≤ C:= by
    have k5: z ∈ Metric.closedBall z₀ r:= Metric.mem_closedBall.2 (Qg rf)
    exact hC _ ⟨z, k5, rfl⟩
  have huZ: ‖u z‖ ≤ ‖u z₀‖ + 1:= or z rf
  have nn: 0 ≤ C:= Qc (norm_nonneg _) hCz
  have a1:   ‖vaf m f z₀ z * u z‖ ≤ C * (‖u z₀‖ + 1):= by
    calc
      ‖vaf m f z₀ z * u z‖
          = ‖vaf m f z₀ z‖ * ‖u z‖ := by simp
      _ ≤ C * (‖u z₀‖ + 1):= by
            exact Qw hCz huZ (norm_nonneg _) nn
  simpa [Function.comp, hq] using a1
theorem vcG
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    vaf m f z₀ z₀ ≠ 0:= by
  let Φ : vab f (Set.univ: Set ℂ) → ℂ :=
    λ   p ↦  if vaa p = z₀ then (1: ℂ)
      else vae m (z₀ / vaa p)
  let a: vab f (Set.univ: Set ℂ) → ℂ := λ p ↦ Φ p - 1
  have wj:    ∀ p, Φ p ≠ 0:= by
    intro p
    by_cases hp: vaa p = z₀
    · simp [Φ, hp]
    · have j3: vaa p ≠ z₀ := hp
      have hz: z₀ / vaa p ≠ (1: ℂ):= by
        intro h
        by_cases i6: vaa p = 0
        · have: z₀ / vaa p = (0: ℂ):= by simp [i6]
          have du:= h
          rw [this] at du
          exact (show False from (by simpa using (show (0: ℂ) ≠ (1: ℂ) from by simp) du))
        · have: z₀ = vaa p:= (Zr i6).1 h
          exact j3 this.symm
      have hE: vae m (z₀ / vaa p) ≠ 0:= by
        intro h0
        have: z₀ / vaa p = (1: ℂ) :=
          (vbb (m:= m) (z:= z₀ / vaa p)).1 h0
        exact hz this
      simp [Φ, hp, hE]
  have gi: ‖z₀‖ ≤ max ‖z₀‖ 1:= Qh _ _
  set R: ℝ := max ‖z₀‖ 1
  have hRpos: 0 < R:= Qf (by norm_num: (0: ℝ) < 1) (Qo _ _)
  let u: vab f (Set.univ: Set ℂ) → ℝ :=
    λ p ↦ (4 * R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1))
  have hu: Summable u:= h_sum.mul_left (4 * R ^ (m + 1))
  have n6    :
      ∀ᶠ p: vab f (Set.univ: Set ℂ) in Filter.cofinite,
        (2 * R: ℝ) < ‖vaa p‖ := by
    have h8: ({p: vab f (Set.univ: Set ℂ) | ‖vaa p‖ ≤
        2 * R} : Set _).Finite:= by
      have: Metric.closedBall (0: ℂ) (2 * R) ⊆ (Set.univ: Set ℂ):= by simp
      exact vat (f:= f) (U:= (Set.univ: Set ℂ)) (B:= 2 * R) this
    have:= h8.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have: ¬ ‖vaa p‖ ≤ 2 * R:= by simpa using hp
    exact QU this
  have q4     :
      ∀ᶠ p in Filter.cofinite, ‖a p‖ ≤ u p:= by
    filter_upwards [n6] with p hp
    have p8: 0 < ‖vaa p‖ := X3 (by nlinarith [hRpos]) hp
    have o5:     ‖z₀ / vaa p‖ ≤ (1 / 2: ℝ):= by
      have n2: 0 < (2 * R: ℝ):= by nlinarith [hRpos]
      have c1: ‖vaa p‖⁻¹ < (2 * R)⁻¹ := by
        simpa [one_div] using (ZE n2 hp)
      have m6: ‖z₀‖ * ‖vaa p‖⁻¹ ≤ R * ‖vaa p‖⁻¹ := by
        refine Qb ?_ (QH.2 (norm_nonneg _))
        exact gi
      have m5: R * ‖vaa p‖⁻¹ < R * (2 * R)⁻¹ :=
        Q1 c1 hRpos
      have c0: ‖z₀‖ * ‖vaa p‖⁻¹ < R * (2 * R)⁻¹ :=
        Q3 m6 m5
      have q1: R * (2 * R)⁻¹ = (1 / 2: ℝ):= by
        have cd: (R: ℝ) ≠ 0:= hRpos.ne'
        have: R * (2 * R)⁻¹ = R / (2 * R):= by simp [div_eq_mul_inv]
        rw [this]
        field_simp [cd]
      have a5: ‖z₀ / vaa p‖ = ‖z₀‖ * ‖vaa p‖⁻¹ := by
        simp [div_eq_mul_inv]
      have js: ‖z₀ / vaa p‖ < (1 / 2: ℝ):= by
        calc
          ‖z₀ / vaa p‖ = ‖z₀‖ * ‖vaa p‖⁻¹ := a5
          _ < R * (2 * R)⁻¹ := c0
          _ = (1 / 2: ℝ):= q1
      exact Qg js
    have hE :
        ‖vae m (z₀ / vaa p) - 1‖ ≤
          4 * ‖z₀ / vaa p‖ ^ (m + 1) :=
      vbf (m:= m) (z:= z₀ / vaa p) o5
    have m2     :
        ‖z₀ / vaa p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖vaa p‖⁻¹ ^ (m + 1)):= by
      have: ‖z₀ / vaa p‖ = ‖z₀‖ * ‖vaa p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have: (‖z₀‖ * ‖vaa p‖⁻¹) ^ (m + 1) =
          ‖z₀‖ ^ (m + 1) * (‖vaa p‖⁻¹ ^ (m + 1)):= by
        simp [mul_pow]
      rw [this]
      have al: ‖z₀‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z₀) gi (m + 1)
      gcongr
    have xq: vaa p ≠ z₀ := by
      intro h
      have: ‖vaa p‖ ≤ R:= by
        simp [h, R]
      exact (XF this) (X3 (by nlinarith [hRpos]) hp)
    have ha: ‖a p‖ = ‖vae m (z₀ / vaa p) - 1‖ := by
      simp [a, Φ, xq, sub_eq_add_neg]
    calc
      ‖a p‖ = ‖vae m (z₀ / vaa p) - 1‖ := ha
      _ ≤ 4 * ‖z₀ / vaa p‖ ^ (m + 1):= by
            simpa [sub_eq_add_neg, add_comm] using hE
      _ ≤ 4 * (R ^ (m + 1) * (‖vaa p‖⁻¹ ^ (m + 1))):= by
            gcongr
      _ = u p:= by
            simp [u, mul_assoc, mul_comm]
  have gr: Summable (λ p ↦ ‖a p‖):= by
    refine (Summable.of_norm_bounded_eventually (E:= ℝ) (f:= λ p ↦ ‖a p‖) (g:= u) hu ?_)
    filter_upwards [q4] with p hp
    simpa [Real.norm_eq_abs, Q5 (norm_nonneg (a p))] using hp
  have gm :
      (∏' p: vab f (Set.univ: Set ℂ), (1 + a p)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (R:= ℂ) (f:= a) (hf:= λ p ↦ by
      simpa [a, Φ, add_sub_cancel] using wj p) gr
  have: (∏' p: vab f (Set.univ: Set ℂ), (1 + a p)) =
      vaf m f z₀ z₀ := by
    simp [a, Φ, vaf, vfa]
  exact by
    intro h0
    exact gm (by simpa [this] using h0)
end Complex.Hadamard
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem vcg
    (m: ℕ) (f: ℂ → ℂ) (z₀ : ℂ) (k: ℕ)
    (s: Finset (vab f (Set.univ: Set ℂ))) :
    DifferentiableOn ℂ (λ z: ℂ ↦ (vag m f s z) / (z - z₀) ^ k)
      ((Set.univ: Set ℂ) \ {z₀}):= by
  have v3: DifferentiableOn ℂ (vag m f s) (Set.univ: Set ℂ):= by
    exact (vbM m f s).differentiableOn
  have ja: DifferentiableOn ℂ (λ z: ℂ ↦ (z - z₀) ^ k) ((Set.univ: Set ℂ) \ {z₀}):= by
    have: Differentiable ℂ (λ z: ℂ ↦ (z - z₀) ^ k):= by
      fun_prop
    exact this.differentiableOn
  by_cases hk: k = 0
  · subst hk
    simpa [pow_zero] using! (v3.mono (by intro z hz; exact hz.1))
  · have d5: ∀ z ∈ ((Set.univ: Set ℂ) \ {z₀}), (λ z: ℂ ↦ (z - z₀) ^ k) z ≠ 0:= by
      intro z hz
      have m3 : z ≠ z₀ := by
        simpa [Set.mem_sdiff, QS] using hz.2
      exact Zh _ (Qz.mpr m3)
    have iy :
        DifferentiableOn ℂ (λ z: ℂ ↦ ((z - z₀) ^ k)⁻¹) ((Set.univ: Set ℂ) \ {z₀}) :=
      ja.inv d5
    simpa [div_eq_mul_inv] using! (v3.mono (by intro z hz; exact hz.1)).mul iy
theorem vbV
    (m: ℕ) (f: ℂ → ℂ) (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k: ℕ): DifferentiableOn ℂ
      (λ z: ℂ ↦ (vac m f (Set.univ: Set ℂ) z) / (z - z₀) ^ k)
      ((Set.univ: Set ℂ) \ {z₀}):= by
  have u9: IsOpen ((Set.univ: Set ℂ) \ {z₀}):= by
    have ki: ((Set.univ: Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z; simp
    simp [ki]
  have n5 :=
    vaN
      (m:= m) (f:= f) h_sum (z₀ := z₀) (k:= k)
  refine n5.differentiableOn ?_ u9
  refine Qe ?_
  intro s
  exact vcg (m:= m) (f:= f) (z₀ := z₀) (k:= k) s
theorem vbr
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ): ∃ r > 0, DifferentiableOn ℂ (Function.update
          (λ   z: ℂ ↦  (vac m f (Set.univ: Set ℂ) z) /
            (z - z₀) ^ (vad (f:= f) z₀).card) z₀
          (limUnder (𝓝[≠] z₀) (λ z: ℂ ↦ (vac m f (Set.univ: Set ℂ) z) /
                (z - z₀) ^ (vad (f:= f) z₀).card)))
        (Metric.ball z₀ r):= by
  rcases vbw (m:= m) (f:= f)
      (h_sum:= h_sum) (z₀ := z₀) with ⟨r, hrpos, a71⟩
  refine ⟨r, hrpos, ?_⟩
  have xx: Metric.ball z₀ r ∈ 𝓝 z₀ := QW z₀ hrpos
  have d6:    DifferentiableOn ℂ (λ z: ℂ ↦
        (vac m f (Set.univ: Set ℂ) z) /
          (z - z₀) ^ (vad (f:= f) z₀).card)
      ((Metric.ball z₀ r) \ {z₀}):= by
    have fh :=
      vbV
        (m:= m) (f:= f) h_sum (z₀ := z₀)
        (k:= (vad (f:= f) z₀).card)
    refine fh.mono ?_
    intro z hz
    exact ⟨by simp, hz.2⟩
  have hb: BddAbove (norm ∘ (λ z: ℂ ↦ (vac m f (Set.univ: Set ℂ) z) /
      (z - z₀) ^ (vad (f:= f) z₀).card) ''
    ((Metric.ball z₀ r) \ {z₀})):= a71
  simpa using
    (Complex.differentiableOn_update_limUnder_of_bddAbove (f:= λ z: ℂ ↦
        (vac m f (Set.univ: Set ℂ) z) /
          (z - z₀) ^ (vad (f:= f) z₀).card)
      (s:= Metric.ball z₀ r) (c:= z₀) xx d6 hb)
theorem vbx
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ): AnalyticAt ℂ (Function.update (λ z: ℂ ↦
          (vac m f (Set.univ: Set ℂ) z) /
        (z - z₀) ^ (vad (f:= f) z₀).card) z₀
        (limUnder (𝓝[≠] z₀) (λ z: ℂ ↦ (vac m f (Set.univ: Set ℂ) z) /
              (z - z₀) ^ (vad (f:= f) z₀).card)))
      z₀ := by
  rcases
      vbr
        (m:= m) (f:= f) h_sum (z₀ := z₀) with ⟨r, hrpos, d6⟩
  let g: ℂ → ℂ :=
    Function.update
      (λ   z: ℂ ↦
        (vac m f (Set.univ: Set ℂ) z) /
          (z - z₀) ^ (vad (f:= f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) λ z: ℂ ↦
        (vac m f (Set.univ: Set ℂ) z) /
          (z - z₀) ^ (vad (f:= f) z₀).card)
  have b4: ContinuousAt g z₀ :=
    (d6.differentiableAt (QW z₀ hrpos)).continuousAt
  have hd :
      ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ g z:= by
    have cz: Metric.ball z₀ r ∈ 𝓝[≠] z₀ := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ?_
      refine ⟨Metric.ball z₀ r, QW z₀ hrpos, ?_⟩
      intro z hz
      exact hz.1
    filter_upwards [cz] with z hz
    exact (d6 z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  simpa [g] using Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd b4
theorem vcb
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ q: ℂ → ℂ,
      AnalyticAt ℂ q z₀ ∧
        q z₀ =
          limUnder (𝓝[≠] z₀) (λ z: ℂ ↦
            (vac m f (Set.univ: Set ℂ) z) /
              (z - z₀) ^ (vad (f:= f) z₀).card) ∧
        ∀ z: ℂ, z ≠ z₀ →
          q z =
            (vac m f (Set.univ: Set ℂ) z) /
              (z - z₀) ^ (vad (f:= f) z₀).card:= by
  let q: ℂ → ℂ :=
    Function.update
      (λ   z: ℂ ↦
        (vac m f (Set.univ: Set ℂ) z) /
          (z - z₀) ^ (vad (f:= f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) λ z: ℂ ↦
        (vac m f (Set.univ: Set ℂ) z) /
          (z - z₀) ^ (vad (f:= f) z₀).card)
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [q] using
      vbx
        (m:= m) (f:= f) (h_sum:= h_sum) (z₀ := z₀)
  · simp [q]
  · intro z hz
    simp [q, Function.update_of_ne hz]
theorem vaU
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) z₀ =
      (vad (f:= f) z₀).card:= by
  set k: ℕ := (vad (f:= f) z₀).card
  let F: ℂ → ℂ := vac m f (Set.univ: Set ℂ)
  let q0: ℂ → ℂ := λ z ↦ F z / (z - z₀) ^ k
  rcases vcb
      (m:= m) (f:= f) (h_sum:= h_sum) (z₀ := z₀) with
    ⟨q, hqA, pb, nw⟩
  have v2: DifferentiableOn ℂ F (Set.univ: Set ℂ) :=
    vau (m:= m) (f:= f) h_sum
  have n0: AnalyticAt ℂ F z₀ := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Qe ?_
    intro z
    have: DifferentiableWithinAt ℂ F (Set.univ: Set ℂ) z:= v2 z (by simp)
    exact this.differentiableAt (by simp)
  rcases
      vba (m:= m) (f:= f) (h_sum:= h_sum)
      (z₀ := z₀)
    with ⟨ε, hε, u, gk, i2, b8⟩
  let g: ℂ → ℂ := λ z ↦ (vaf m f z₀ z) * u z
  have jd: DifferentiableOn ℂ (vaf m f z₀)
      (Set.univ: Set ℂ) :=
    vaW (m:= m) (f:= f) (z₀ := z₀) h_sum
  have je: ContinuousAt (vaf m f z₀) z₀ :=
    (jd z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have tw: ContinuousAt g z₀ := (je.mul gk.continuousAt)
  have r9: g z₀ ≠ 0:= by
    have ur: vaf m f z₀ z₀ ≠ 0 :=
      vcG (m:= m) (f:= f) (z₀ := z₀) h_sum
    exact QL ur i2
  have pg: ∀ᶠ z in 𝓝[≠] z₀, z ∈ (({z₀} : Set ℂ)ᶜ) :=
    ZH
      (self_mem_nhdsWithin: (({z₀} : Set ℂ)ᶜ) ∈ 𝓝[≠] z₀) (λ _ hz ↦ hz)
  have d5: ∀ᶠ z in 𝓝[≠] z₀, z ≠ z₀ := by
    filter_upwards [pg] with z hz
    simpa [Set.mem_compl_singleton_iff] using hz
  have wx:    Tendsto q0 (𝓝[≠] z₀) (𝓝 (g z₀)):= by
    have j1: ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ ε :=
      ZH
        (mem_nhdsWithin_of_mem_nhds (QW z₀ hε)) (λ _ hz ↦ hz)
    have i8: q0 =ᶠ[𝓝[≠] z₀] g:= by
      filter_upwards [j1, d5] with z hz w4
      have hq:= b8 z hz w4
      simpa [q0, F, k, g, smul_eq_mul] using hq
    exact (tw.continuousWithinAt.tendsto.congr' i8.symm)
  have a50: limUnder (𝓝[≠] z₀) q0 = g z₀ := wx.limUnder_eq
  have hq0: q z₀ ≠ 0:= by
    have ko : q z₀ = limUnder (𝓝[≠] z₀) q0:= by
      simpa [q0, F, k] using pb
    have: q z₀ = g z₀ := ko.trans a50
    exact this.symm ▸ r9
  have ix:        (λ z: ℂ ↦ F z) =ᶠ[𝓝[≠] z₀] λ z: ℂ ↦ (z - z₀) ^ k • q z:= by
    filter_upwards [d5] with z hz
    have i9: (z - z₀) ^ k ≠ 0:= Zh _ (Qz.mpr hz)
    have hq: q z = q0 z:= by simpa [q0, F, k] using nw z hz
    have a1:   (z - z₀) ^ k * q0 z = F z:= by
      calc
        (z - z₀) ^ k * q0 z
            = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k):= by
                simp [q0, div_eq_mul_inv, mul_assoc]
        _ = F z:= by
              simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) i9)
    have: F z = (z - z₀) ^ k * q z:= by
      calc
        F z = (z - z₀) ^ k * q0 z:= a1.symm
        _ = (z - z₀) ^ k * q z:= by simp [hq]
    simpa [smul_eq_mul] using this
  have uo: ContinuousAt F z₀ :=
    (v2 z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have un: ContinuousAt q z₀ := hqA.continuousAt
  have qj:      F z₀ = (z₀ - z₀) ^ k • q z₀ := by
    have ht1: Tendsto F (𝓝[≠] z₀) (𝓝 (F z₀)):= uo.continuousWithinAt.tendsto
    have a6 :
        Tendsto (λ z: ℂ ↦ (z - z₀) ^ k) (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k)) :=
      ((continuousAt_id.sub continuousAt_const).pow k).continuousWithinAt.tendsto
    have ht2 :
        Tendsto (λ z: ℂ ↦ (z - z₀) ^ k • q z) (𝓝[≠] z₀)
          (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      a6.mul (un.continuousWithinAt.tendsto)
    have a26 : Tendsto F (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      ht2.congr' ix.symm
    exact ZY ht1 a26
  have f3:   ∀ᶠ z in 𝓝 z₀, F z = (z - z₀) ^ k • q z:= by
    have va: Metric.ball z₀ 1 ∈ 𝓝 z₀ := QW z₀ (by norm_num)
    have qf : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ 1 :=
      ZH va (λ _ hz ↦ hz)
    filter_upwards [qf] with z _hz
    by_cases d0: z = z₀
    · subst d0
      simpa using qj
    · have i9:    (z - z₀) ^ k ≠ 0:= Zh _ (Qz.mpr d0)
      have hq: q z = q0 z:= by simpa [q0, F, k] using nw z d0
      have a1:   (z - z₀) ^ k * q0 z = F z:= by
        calc
          (z - z₀) ^ k * q0 z
              = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k):= by
                  simp [q0, div_eq_mul_inv, mul_assoc]
          _ = F z:= by
                simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) i9)
      have: F z = (z - z₀) ^ k * q z:= by
        calc
          F z = (z - z₀) ^ k * q0 z:= a1.symm
          _ = (z - z₀) ^ k * q z:= by simp [hq]
      simpa [smul_eq_mul] using this
  have io : analyticOrderAt F z₀ = k :=
    (n0.analyticOrderAt_eq_natCast (n:= k)).2 ⟨q, hqA, hq0, f3⟩
  have yk: analyticOrderNatAt F z₀ = k:= by
    simp [analyticOrderNatAt, io]
  simpa [F, k] using yk
theorem vaH
    (m: ℕ) {f: ℂ → ℂ} (hf: Differentiable ℂ f)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    {z₀ : ℂ} (gc : z₀ ≠ 0) :
    analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) z₀ =
      analyticOrderNatAt f z₀ := by
  have hcp :
      analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) z₀ =
        (vad (f:= f) z₀).card :=
    vaU (m:= m) (f:= f) (h_sum:= h_sum)
      (z₀ := z₀)
  have mr :
      (vad (f:= f) z₀).card = analyticOrderNatAt f z₀ :=
    vaA (hf:= hf) (z₀ := z₀) gc
  simpa [mr] using hcp
end Complex.Hadamard
end
section
namespace Complex.Hadamard
open scoped Topology
open Set
lemma vak {f: ℂ → ℂ} (hf: Differentiable ℂ f)
    (hnot: ∃ z: ℂ, f z ≠ 0) :
    ∀ z: ℂ, analyticOrderAt f z ≠ ⊤ := by
  rcases hnot with ⟨z1, f1⟩
  have yx: AnalyticOnNhd ℂ f (Set.univ: Set ℂ):= by
    intro z hz
    exact (Differentiable.analyticAt (f:= f) hf z)
  have cn: analyticOrderAt f z1 ≠ ⊤ := by
    have: analyticOrderAt f z1 = 0 :=
      (hf.analyticAt z1).analyticOrderAt_eq_zero.2 f1
    simp [this]
  intro z
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hf:= yx)
    (U:= (Set.univ: Set ℂ)) (x:= z1) (y:= z) (by simpa using isPreconnected_univ)
    (by simp) (by simp) cn
lemma vdk
    {f: ℂ → ℂ} (hf: Differentiable ℂ f) (hnot: ∃ z: ℂ, f z ≠ 0)
    {B r: ℝ} (hrpos: 0 < r) (hBr: r ≤ B) (ax: ∀ p: vab f (Set.univ: Set ℂ),
      ‖vaa p‖ ≤ B → r ≠ ‖vaa p‖) :
    ∀ u: ℂ, ‖u‖ = r → f u ≠ 0:= by
  intro u hur
  have i2: u ≠ 0:= by
    intro i2
    subst i2
    have: (0: ℝ) = r:= by simpa using hur
    exact (QI hrpos) this.symm
  intro a59
  have w9: analyticOrderAt f u ≠ ⊤ :=
    vak (f:= f) hf hnot u
  have ky:       analyticOrderNatAt f u ≠ 0:= by
    intro h0
    have hEN: (analyticOrderNatAt f u: ENat) = 0:= by simp [h0]
    have a86: analyticOrderAt f u = 0:= by
      have b5: (analyticOrderNatAt f u: ENat) = analyticOrderAt f u :=
        Nat.cast_analyticOrderNatAt (f:= f) (z₀ := u) w9
      simpa [b5] using hEN
    have n0: AnalyticAt ℂ f u:= Differentiable.analyticAt (f:= f) hf u
    exact ((n0.analyticOrderAt_eq_zero).1 a86) a59
  have jf: 0 < (vad (f:= f) u).card:= by
    have g7 :=
      vaA (hf:= hf) (z₀ := u) i2
    have: 0 < analyticOrderNatAt f u:= Zp ky
    simpa [g7] using this
  rcases Finset.card_pos.mp jf with ⟨p, hp⟩
  have nz: vaa p = u :=
    (vai (f:= f) (z₀ := u) p).1 hp
  have st: ‖vaa p‖ ≤ B:= by
    have: ‖vaa p‖ = r:= by simp [nz, hur]
    simpa [this] using hBr
  have: r ≠ ‖vaa p‖ := ax p st
  exact this (by simp [nz, hur])
theorem vbN
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderAt (vac m f (Set.univ: Set ℂ)) z₀ =
      ((vad (f:= f) z₀).card: ℕ∞):= by
  let F: ℂ → ℂ := vac m f (Set.univ: Set ℂ)
  have ni   :
      analyticOrderNatAt F z₀ = (vad (f:= f) z₀).card:= by
    simpa [F] using
      (vaU
        (m:= m) (f:= f) (h_sum:= h_sum) (z₀ := z₀))
  have x9: DifferentiableOn ℂ F (Set.univ: Set ℂ):= by
    simpa [F] using vau (m:= m) (f:= f) h_sum
  have d6: Differentiable ℂ F:= by
    intro z
    exact (x9 z (by simp)).differentiableAt (by simp)
  have w9: analyticOrderAt F z₀ ≠ ⊤ :=
    vak (hf:= d6)
      ⟨0, by simp [F, vaC]⟩ z₀
  have b5: (analyticOrderNatAt F z₀ : ℕ∞) = analyticOrderAt F z₀ :=
    Nat.cast_analyticOrderNatAt (f:= F) (z₀ := z₀) w9
  have nh       :
      (analyticOrderNatAt F z₀ : ℕ∞) =
        ((vad (f:= f) z₀).card: ℕ∞):= by
    simp [ni]
  simpa [F, b5] using nh
theorem vbk
    (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    {z: ℂ} (hz: ∀ p: vab f (Set.univ: Set ℂ), z ≠ vaa p) :
    vac m f (Set.univ: Set ℂ) z ≠ 0:= by
  let F: ℂ → ℂ := vac m f (Set.univ: Set ℂ)
  have bp: vad (f:= f) z = ∅ := by
    ext p
    constructor
    · intro hp
      exact False.elim (hz p ((vai (f:= f) (z₀ := z) p).1 hp).symm)
    · intro hp
      simp at hp
  have j5     :
      analyticOrderAt F z = (0: ℕ∞):= by
    have h :=
      vbN
        (m:= m) (f:= f) (h_sum:= h_sum) (z₀ := z)
    simpa [F, bp] using h
  have n0: AnalyticAt ℂ F z:= by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Qe ?_
    intro w
    exact (((vau m f h_sum) w
      (by simp)).differentiableAt (by simp))
  exact (n0.analyticOrderAt_eq_zero).1 j5
theorem vbA
    {f: ℂ → ℂ} {z: ℂ}
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (2: ℕ)))
    (hz: ∀ p: vab f (Set.univ: Set ℂ), z ≠ vaa p) :
    logDeriv (vac 1 f (Set.univ: Set ℂ)) z =
      ∑' p: vab f (Set.univ: Set ℂ),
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
variable {X: Type*} [PseudoMetricSpace X]
variable {x: X} {r R: ℝ}
open scoped Function
variable {ι : Type*} [LinearOrder ι] [SuccOrder ι]
end Metric
namespace Metric
variable {X: Type*} [PseudoEMetricSpace X]
open scoped Function
variable {ι : Type*} [LinearOrder ι] [SuccOrder ι]
end Metric
namespace Metric
variable {X: Type*} [PseudoMetricSpace X]
variable {x: X} {r R: ℝ}
end Metric
end
section
namespace Complex.Hadamard
open Filter Topology Set Complex
open scoped BigOperators Topology
noncomputable def vaj (m: ℕ) (f: ℂ → ℂ) (z: ℂ): ℂ :=
  z ^ (analyticOrderNatAt f 0) * vac m f (Set.univ: Set ℂ) z
theorem vas (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (vac m f (Set.univ: Set ℂ)):= by
  intro z
  have x9 :
      DifferentiableOn ℂ (vac m f (Set.univ: Set ℂ)) (Set.univ: Set ℂ) :=
    vau (m:= m) (f:= f) h_sum
  exact (x9 z (by simp)).differentiableAt (by simp)
theorem vaY (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) (z: ℂ) :
    AnalyticAt ℂ (vac m f (Set.univ: Set ℂ)) z :=
  (vas m f h_sum).analyticAt z
theorem vbD (m: ℕ) (f: ℂ → ℂ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (vaj m f):= by
  have ul: Differentiable ℂ (vac m f (Set.univ: Set ℂ)):= by
    exact vas m f h_sum
  simpa [vaj] using! (Xj.pow (analyticOrderNatAt f 0)).mul ul
theorem vdJ {m: ℕ} {f: ℂ → ℂ} (hf: Differentiable ℂ f)
    (hnot: ∃ z: ℂ, f z ≠ 0) (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) {z: ℂ} (hz: f z ≠ 0): vaj m f z ≠ 0:= by
  have fl: ∀ w: ℂ, analyticOrderAt f w ≠ ⊤ :=
    vak (hf:= hf) hnot
  have zm: AnalyticAt ℂ f z:= hf.analyticAt z
  have bd: analyticOrderNatAt f z = 0:= by
    have: analyticOrderAt f z = 0:= (zm.analyticOrderAt_eq_zero).2 hz
    have b5: (analyticOrderNatAt f z: ℕ∞) = analyticOrderAt f z :=
      Nat.cast_analyticOrderNatAt (f:= f) (z₀ := z) (fl z)
    have: (analyticOrderNatAt f z: ℕ∞) = 0:= by simp [b5, this]
    exact_mod_cast this
  have jk: AnalyticAt ℂ (vac m f (Set.univ: Set ℂ)) z:= by
    exact vaY m f h_sum z
  by_cases d0: z = 0
  · subst d0
    have xr: analyticOrderNatAt f 0 = 0:= by simpa using bd
    simp [vaj, xr, vaC]
  · have hp: z ^ (analyticOrderNatAt f 0) ≠ 0:= Zh _ d0
    have bq           :
        analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) z = 0:= by
      simpa [bd] using
        (vaH (m:= m) (hf:= hf)
          (h_sum:= h_sum) (z₀ := z) d0)
    have jb:        vac m f (Set.univ: Set ℂ) z ≠ 0:= by
      have f7 :
          Differentiable ℂ (vac m f (Set.univ: Set ℂ)):= by
        exact vas m f h_sum
      have c9 :
          analyticOrderAt (vac m f (Set.univ: Set ℂ)) z ≠ ⊤ :=
        vak (hf:= f7)
          ⟨0, by simp [vaC]⟩ z
      have cw          :
          (analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) z: ℕ∞) =
            analyticOrderAt (vac m f (Set.univ: Set ℂ)) z :=
        Nat.cast_analyticOrderNatAt
          (f:= vac m f (Set.univ: Set ℂ)) (z₀ := z) c9
      have: analyticOrderAt (vac m f (Set.univ: Set ℂ)) z = 0:= by
        have :
            (analyticOrderNatAt
              (vac m f (Set.univ: Set ℂ)) z: ℕ∞) = 0:= by
          exact_mod_cast bq
        simp [cw] at this
        simpa using this
      exact (jk.analyticOrderAt_eq_zero).1 this
    exact QL hp jb
lemma vcr
    (m: ℕ) (f: ℂ → ℂ) (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) 0 = 0:= by
  have f7 :
      Differentiable ℂ (vac m f (Set.univ: Set ℂ)):= by
    exact vas m f h_sum
  have c9 :
      analyticOrderAt (vac m f (Set.univ: Set ℂ)) 0 ≠ ⊤ :=
    vak (hf:= f7)
      ⟨0, by simp [vaC]⟩ 0
  have m9: AnalyticAt ℂ (vac m f (Set.univ: Set ℂ)) 0 :=
    f7.analyticAt 0
  have y2: vac m f (Set.univ: Set ℂ) 0 ≠ 0:= by
    simp [vaC]
  have: analyticOrderAt (vac m f (Set.univ: Set ℂ)) 0 = 0 :=
    (m9.analyticOrderAt_eq_zero).2 y2
  have b5    :
      (analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) 0: ℕ∞) =
        analyticOrderAt (vac m f (Set.univ: Set ℂ)) 0 :=
    Nat.cast_analyticOrderNatAt
      (f:= vac m f (Set.univ: Set ℂ)) (z₀ := (0: ℂ)) c9
  have :
      (analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) 0: ℕ∞) =
        0:= by
    simp [b5, this]
  exact_mod_cast this
theorem vdU
    (m: ℕ) {f: ℂ → ℂ} (hf: Differentiable ℂ f)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) (z: ℂ) :
    analyticOrderNatAt (vaj m f) z = analyticOrderNatAt f z:= by
  by_cases d0: z = 0
  · subst d0
    have ai: AnalyticAt ℂ (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) 0:= by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have g5 :
        analyticOrderAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) 0 ≠ ⊤ :=
      vak
        (hf:= (Xj.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ 0
    have m9: AnalyticAt ℂ (vac m f (Set.univ: Set ℂ)) 0:= by
      exact vaY m f h_sum 0
    have y2 :
        analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) 0 = 0 :=
      vcr (m:= m) (f:= f) h_sum
    have a57:  analyticOrderNatAt (λ z: ℂ ↦ z) 0 = 1:= by
      have fg: Differentiable ℂ (λ z: ℂ ↦ z):= differentiable_id
      have a3   :
          (MeromorphicOn.divisor (λ z: ℂ ↦ z) (Set.univ: Set ℂ)) 0 =
            (analyticOrderNatAt (λ z: ℂ ↦ z) 0: ℤ):= by
        simpa using
          (vaw
            (f:= λ z: ℂ ↦ z) fg 0)
      have za:    (MeromorphicOn.divisor (λ z: ℂ ↦ z) (Set.univ: Set ℂ)) 0 = 1:= by
        simpa using
          (MeromorphicOn.divisor_sub_const_self (z₀ := (0: ℂ))
            (U:= (Set.univ: Set ℂ)) (by simp))
      have: (analyticOrderNatAt (λ z: ℂ ↦ z) 0: ℤ) = 1:= by
        simpa [a3] using za
      exact_mod_cast this
    have eo    :
        analyticOrderNatAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) 0 =
          analyticOrderNatAt f 0:= by
      have a56: AnalyticAt ℂ (λ z: ℂ ↦ z) 0:= by
        simpa [id] using! (analyticAt_id: AnalyticAt ℂ (id: ℂ → ℂ) 0)
      simpa [a57] using! (analyticOrderNatAt_pow (hf:= a56) (n:= analyticOrderNatAt f 0))
    have a1   :
        analyticOrderNatAt (vaj m f) 0 =
          analyticOrderNatAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) 0 +
            analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) 0:= by
      have v4 :
          analyticOrderAt (vac m f (Set.univ: Set ℂ)) 0 ≠ ⊤ :=
        vak
          (hf:= vas m f h_sum)
          ⟨0, by simp [vaC]⟩ 0
      simpa [vaj] using!
        analyticOrderNatAt_mul (hf:= ai) (hg:= m9)
          (hf' := g5) (hg' := v4)
    simp [a1, eo, y2]
  · have ai:    AnalyticAt ℂ (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) z:= by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have g5 :
        analyticOrderAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) z ≠ ⊤ :=
      vak
        (hf:= (Xj.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ z
    have eo:    analyticOrderNatAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) z = 0:= by
      have m3 : (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) z ≠ 0:= by
        simp [d0]
      have: analyticOrderAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) z = 0 :=
        ((ai).analyticOrderAt_eq_zero).2 m3
      have b5: (analyticOrderNatAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) z: ℕ∞) =
          analyticOrderAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) z :=
        Nat.cast_analyticOrderNatAt
          (f:= λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) (z₀ := z) g5
      have: (analyticOrderNatAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) z: ℕ∞) = 0:= by
        simp [b5, this]
      exact_mod_cast this
    have jc        :
        analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) z =
          analyticOrderNatAt f z :=
      vaH
        (m:= m) (hf:= hf) (h_sum:= h_sum) (z₀ := z) d0
    have m9: AnalyticAt ℂ (vac m f (Set.univ: Set ℂ)) z:= by
      exact vaY m f h_sum z
    have c9 :
        analyticOrderAt (vac m f (Set.univ: Set ℂ)) z ≠ ⊤ :=
      vak
        (hf:= vas m f h_sum)
        ⟨0, by simp [vaC]⟩ z
    have a1   :
        analyticOrderNatAt (vaj m f) z =
          analyticOrderNatAt (λ z: ℂ ↦ z ^ analyticOrderNatAt f 0) z +
            analyticOrderNatAt (vac m f (Set.univ: Set ℂ)) z:= by
      simpa [vaj] using!
        analyticOrderNatAt_mul (hf:= ai) (hg:= m9)
          (hf' := g5) (hg' := c9)
    simp [a1, eo, jc]
theorem vfF
    (m: ℕ) {f: ℂ → ℂ} (hf: Differentiable ℂ f)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (vaj m f) (Set.univ: Set ℂ) =
      MeromorphicOn.divisor f (Set.univ: Set ℂ):= by
  ext z
  have b1: Differentiable ℂ (vaj m f) :=
    vbD (m:= m) f h_sum
  have iw: Differentiable ℂ f:= hf
  have t3   :
      (MeromorphicOn.divisor (vaj m f) (Set.univ: Set ℂ)) z =
        (analyticOrderNatAt (vaj m f) z: ℤ):= by
    simpa using (vaw (f:= vaj m f) b1 z)
  have hfz :
      (MeromorphicOn.divisor f (Set.univ: Set ℂ)) z =
        (analyticOrderNatAt f z: ℤ):= by
    simpa using (vaw (f:= f) iw z)
  simp [t3, hfz, vdU (m:= m) (hf:= hf) (h_sum:= h_sum) z]
theorem vel
    (m: ℕ) {f: ℂ → ℂ} (hf: Differentiable ℂ f) (hnot: ∃ z: ℂ, f z ≠ 0)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (λ z: ℂ ↦ f z / vaj m f z) (Set.univ: Set ℂ) = 0:= by
  have x7: MeromorphicOn f (Set.univ: Set ℂ):= by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have b1: Differentiable ℂ (vaj m f) :=
    vbD (m:= m) f h_sum
  have k8: MeromorphicOn (vaj m f) (Set.univ: Set ℂ):= by
    intro z hz
    exact (b1.analyticAt z).meromorphicAt
  rcases hnot with ⟨z1, f1⟩
  have n4: vaj m f z1 ≠ 0 :=
    vdJ (m:= m) (f:= f) hf ⟨z1, f1⟩ h_sum f1
  have v1:              ∀ z ∈ (Set.univ: Set ℂ), meromorphicOrderAt f z ≠ ⊤ := by
    intro z gf
    have g4: meromorphicOrderAt f z1 ≠ ⊤ := by
      have a63: MeromorphicAt f z1:= x7 z1 (by simp)
      have b4: ContinuousAt f z1:= (hf.differentiableAt).continuousAt
      have j6: ∀ᶠ w in 𝓝 z1, f w ≠ 0 :=
        (b4.ne_iff_eventually_ne continuousAt_const).1 f1
      have g6: ∀ᶠ w in 𝓝[≠] z1, f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds j6
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf:= a63)).2 g6
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf:= x7)
      (x:= z1) (hU:= isPreconnected_univ) (h₁x:= by simp) (hy:= by simp) g4
  have jp                :
      ∀ z ∈ (Set.univ: Set ℂ), meromorphicOrderAt (vaj m f) z ≠ ⊤ := by
    intro z gf
    have g4: meromorphicOrderAt (vaj m f) z1 ≠ ⊤ := by
      have ui: MeromorphicAt (vaj m f) z1:= k8 z1 (by simp)
      have b4: ContinuousAt (vaj m f) z1 :=
        (b1.differentiableAt).continuousAt
      have j6: ∀ᶠ w in 𝓝 z1, vaj m f w ≠ 0 :=
        (b4.ne_iff_eventually_ne continuousAt_const).1 n4
      have g6: ∀ᶠ w in 𝓝[≠] z1, vaj m f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds j6
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf:= ui)).2 g6
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf:= k8)
      (x:= z1) (hU:= isPreconnected_univ) (h₁x:= by simp) (hy:= by simp) g4
  have r2                :
      ∀ z ∈ (Set.univ: Set ℂ),
        meromorphicOrderAt (λ z: ℂ ↦ (vaj m f z)⁻¹) z ≠ ⊤ := by
    intro z gf
    have z2 :
        MeromorphicOn (λ z: ℂ ↦ (vaj m f z)⁻¹) (Set.univ: Set ℂ) :=
      k8.inv
    have g4         :
        meromorphicOrderAt (λ z: ℂ ↦ (vaj m f z)⁻¹) z1 ≠ ⊤ := by
      have tn: MeromorphicAt (λ z: ℂ ↦ (vaj m f z)⁻¹) z1 :=
        z2 z1 (by simp)
      have cx: ContinuousAt (vaj m f) z1 :=
        (b1.differentiableAt).continuousAt
      have b4: ContinuousAt (λ z: ℂ ↦ (vaj m f z)⁻¹) z1 :=
        cx.inv₀ n4
      have yl: (λ z: ℂ ↦ (vaj m f z)⁻¹) z1 ≠ 0:= by
        simpa using inv_ne_zero n4
      have j6 :
          ∀ᶠ w in 𝓝 z1, (λ z: ℂ ↦ (vaj m f z)⁻¹) w ≠ 0 :=
        (b4.ne_iff_eventually_ne continuousAt_const).1 yl
      have g6 :
          ∀ᶠ w in 𝓝[≠] z1, (λ z: ℂ ↦ (vaj m f z)⁻¹) w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds j6
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf:= tn)).2 g6
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf:= z2)
      (x:= z1) (hU:= isPreconnected_univ) (h₁x:= by simp) (hy:= by simp) g4
  have fn: MeromorphicOn.divisor (vaj m f) (Set.univ: Set ℂ) =
      MeromorphicOn.divisor f (Set.univ: Set ℂ) :=
    vfF (m:= m) (hf:= hf) (h_sum:= h_sum)
  calc
    MeromorphicOn.divisor (λ z: ℂ ↦ f z / vaj m f z) (Set.univ: Set ℂ)
        = MeromorphicOn.divisor
            (λ z: ℂ ↦ f z * (vaj m f z)⁻¹) (Set.univ: Set ℂ):= by
            simp [div_eq_mul_inv]
    _ = MeromorphicOn.divisor f (Set.univ: Set ℂ) +
          MeromorphicOn.divisor (λ z: ℂ ↦ (vaj m f z)⁻¹) (Set.univ: Set ℂ):= by
          simpa using (MeromorphicOn.divisor_fun_mul (U:= (Set.univ: Set ℂ))
            (f₁ := f) (f₂ := λ z ↦ (vaj m f z)⁻¹) x7 (k8.inv)
            v1 r2)
    _ = MeromorphicOn.divisor f (Set.univ: Set ℂ) -
          MeromorphicOn.divisor (vaj m f) (Set.univ: Set ℂ):= by
          simp [sub_eq_add_neg]
    _ = 0:= by
          simp [fn]
theorem vdu
    (m: ℕ) {f: ℂ → ℂ} (hf: Differentiable ℂ f) (hnot: ∃ z: ℂ, f z ≠ 0)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1))) :
    ∃ H: ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z: ℂ, f z =
      H z * z ^ (analyticOrderNatAt f 0) * vac m f (Set.univ: Set ℂ) z:= by
  let denom: ℂ → ℂ := vaj m f
  let q: ℂ → ℂ := λ z ↦ f z / denom z
  have b1: Differentiable ℂ denom :=
    vbD (m:= m) f h_sum
  have w7: MeromorphicOn q (Set.univ: Set ℂ):= by
    intro z gf
    have a62: MeromorphicAt f z:= (hf.analyticAt z).meromorphicAt
    have uh: MeromorphicAt denom z:= (b1.analyticAt z).meromorphicAt
    simpa [q, denom, div_eq_mul_inv] using! (a62.mul uh.inv)
  let H: ℂ → ℂ := toMeromorphicNFOn q (Set.univ: Set ℂ)
  have hNF: MeromorphicNFOn H (Set.univ: Set ℂ) :=
    meromorphicNFOn_toMeromorphicNFOn q (Set.univ: Set ℂ)
  have fo:    MeromorphicOn.divisor H (Set.univ: Set ℂ) = 0:= by
    have yz: MeromorphicOn.divisor q (Set.univ: Set ℂ) = 0 :=
      vel (m:= m) (f:= f) (hf:= hf)
        (hnot:= hnot) (h_sum:= h_sum)
    simpa [H, yz] using
      (MeromorphicOn.divisor_of_toMeromorphicNFOn
        (f:= q) (U:= (Set.univ: Set ℂ)) w7)
  have hA: AnalyticOnNhd ℂ H (Set.univ: Set ℂ):= by
    have :
        (0: Function.locallyFinsuppWithin (Set.univ: Set ℂ) ℤ) ≤
          MeromorphicOn.divisor H (Set.univ: Set ℂ):= by
      simp [fo]
    exact (MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd (h₁f:= hNF)).1 (by simp [fo])
  have d1: Differentiable ℂ H:= by
    intro z
    exact (hA z (by simp)).differentiableAt
  rcases hnot with ⟨z1, f1⟩
  have n4: denom z1 ≠ 0 :=
    vdJ (m:= m) (f:= f) hf ⟨z1, f1⟩ h_sum f1
  have a39: AnalyticAt ℂ q z1:= by
    have uj: AnalyticAt ℂ denom z1:= b1.analyticAt z1
    exact (hf.analyticAt z1).div uj n4
  have xg: MeromorphicNFAt q z1:= a39.meromorphicNFAt
  have nt: toMeromorphicNFAt q z1 = q:= (toMeromorphicNFAt_eq_self (f:= q) (x:= z1)).2 xg
  have hH1: H z1 = q z1:= by
    have hx: z1 ∈ (Set.univ: Set ℂ):= by simp
    have: toMeromorphicNFOn q (Set.univ: Set ℂ) z1 = toMeromorphicNFAt q z1 z1 :=
      (toMeromorphicNFOn_eq_toMeromorphicNFAt (f:= q) (U:= (Set.univ: Set ℂ)) w7 hx)
    simpa [H, nt] using this
  have vr: H z1 ≠ 0:= by
    have: q z1 ≠ 0:= XU f1 n4
    simpa [hH1] using this
  have fz: ∀ z: ℂ, analyticOrderAt H z ≠ ⊤ := by
    exact vak (hf:= d1) ⟨z1, vr⟩
  have u3:               ∀ z: ℂ, analyticOrderNatAt H z = 0:= by
    intro z
    have wm :
        (MeromorphicOn.divisor H (Set.univ: Set ℂ)) z = (analyticOrderNatAt H z: ℤ):= by
      simpa using (vaw (f:= H) d1 z)
    have: (MeromorphicOn.divisor H (Set.univ: Set ℂ)) z = 0:= by
      simp [fo]
    have: (analyticOrderNatAt H z: ℤ) = 0:= by simpa [wm] using this
    exact_mod_cast this
  have ga: ∀ z: ℂ, H z ≠ 0:= by
    intro z
    have b5: (analyticOrderNatAt H z: ℕ∞) = analyticOrderAt H z :=
      Nat.cast_analyticOrderNatAt (f:= H) (z₀ := z) (fz z)
    have: analyticOrderAt H z = 0:= by
      have: (analyticOrderNatAt H z: ℕ∞) = 0:= by exact_mod_cast (u3 z)
      simpa [b5] using this
    exact ((hA z (by simp)).analyticOrderAt_eq_zero).1 this
  have hfA: AnalyticOnNhd ℂ f (Set.univ: Set ℂ):= λ z gf ↦ hf.analyticAt z
  have ze: AnalyticOnNhd ℂ denom (Set.univ: Set ℂ):= λ z gf ↦ b1.analyticAt z
  have so: AnalyticOnNhd ℂ (λ z ↦ H z * denom z) (Set.univ: Set ℂ) :=
    (hA.mul ze)
  have tg:     f =ᶠ[𝓝 z1] λ z ↦ H z * denom z:= by
    have y0: ∀ᶠ z in 𝓝 z1, denom z ≠ 0 :=
      (b1.differentiableAt.continuousAt.ne_iff_eventually_ne continuousAt_const).1 n4
    have qp:      H =ᶠ[𝓝 z1] q:= by
      have hx: z1 ∈ (Set.univ: Set ℂ):= by simp
      have h7 :
          toMeromorphicNFOn q (Set.univ: Set ℂ) =ᶠ[𝓝 z1] toMeromorphicNFAt q z1:= by
        simpa [H] using (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (f:= q)
          (U:= (Set.univ: Set ℂ)) w7 hx)
      simpa [H, nt] using h7
    filter_upwards [y0, qp] with z wn jm
    have qc: q z * denom z = f z:= by
      dsimp [q]
      field_simp [wn]
    calc
      f z = q z * denom z:= qc.symm
      _ = H z * denom z:= by simp [jm]
  have fh: f = λ z ↦ H z * denom z :=
    AnalyticOnNhd.eq_of_eventuallyEq (hf:= hfA) (hg:= so) tg
  refine ⟨H, d1, ga, ?_⟩
  intro z
  have tt: f z = H z * denom z:= congrArg (λ g ↦ g z) fh
  simpa [denom, vaj, mul_assoc, mul_left_comm, mul_comm] using tt
end Complex.Hadamard
end
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
variable {E: Type*} [NormedAddCommGroup E]
lemma vaz {D: locallyFinsupp E ℤ} {r: ℝ} {z: E}
    (hz: z ∈ (toClosedBall r D).support): ‖z‖ ≤ |r| := by
  have c7: z ∈ closedBall (0: E) |r| := (toClosedBall r D).supportWithinDomain hz
  simpa [mem_closedBall, dist_zero_right] using c7
lemma vaO {D: locallyFinsupp E ℤ} {r: ℝ} {z: E}
    (hz: ‖z‖ ≤ |r|): toClosedBall r D z = D z:= by
  have c7: z ∈ closedBall (0: E) |r| := by
    simpa [mem_closedBall, dist_zero_right] using hz
  simpa using toClosedBall_eval_within (f:= D) c7
lemma vaX
    {D: locallyFinsupp E ℤ} {r: ℝ} {z: E} (rn: z ∈ D.support) (ao: ‖z‖ ≤ |r|) :
    z ∈ (toClosedBall r D).support:= by
  rw [QG]
  rw [vaO ao]
  rwa [QG] at rn
lemma vdo {D: locallyFinsupp E ℤ} {r: ℝ} {z: E}
    (hz: z ∈ (toClosedBall r D).support): z ∈ D.support:= by
  have a5: ‖z‖ ≤ |r| := vaz hz
  rw [QG] at hz ⊢
  rw [vaO a5] at hz
  exact hz
noncomputable def vbh {E: Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D: locallyFinsupp E ℤ) (R: ℝ): ℝ := by
  classical
  exact
    (((finiteSupport (toClosedBall R D) (isCompact_closedBall (0: E) |R|)).toFinset).filter
      (λ z ↦ z ≠ (0: E))).sum λ z ↦ (D z: ℝ)
end Function.locallyFinsuppWithin
namespace Function.locallyFinsuppWithin
theorem vbp
    {R: ℝ} {f: ℂ → ℂ} (hf: Differentiable ℂ f) (hR: R ≠ 0) :
    logCounting (divisor f ⊤) R =
      circleAverage (log ‖f ·‖) 0 R - log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have ez: Meromorphic f:= λ z ↦ (hf.analyticAt z).meromorphicAt
  simpa [top_eq_univ] using
    logCounting_divisor_eq_circleAverage_sub_const (f:= f) ez hR
end Function.locallyFinsuppWithin
end
section
namespace Real
theorem veA {x: ℝ} (hx: 0 ≤ x) :
    log (1 + exp x) ≤ x + log 2:= by
  have a65: (1: ℝ) ≤ exp x:= by
    simpa using (one_le_exp_iff.2 hx)
  have na: 1 + exp x ≤ 2 * exp x:= by linarith
  have b2: log (1 + exp x) ≤ log (2 * exp x) :=
    Qk (by positivity) na
  calc
    log (1 + exp x) ≤ log (2 * exp x):= b2
    _ = log 2 + x:= by simp [log_mul, add_comm]
    _ = x + log 2:= by ring
theorem vdP {x y: ℝ} (hy: 0 ≤ y) (hx: 0 ≤ x)
    (r4: y ≤ exp x) :
    log (1 + y) ≤ x + log 2:= by
  have a0: 0 < (1: ℝ) + y:= by linarith
  have a4: (1: ℝ) + y ≤ 1 + exp x:= by linarith
  exact (Qk a0 a4).trans (veA hx)
theorem vfD {x y: ℝ} (hy: 0 ≤ y) (r4: log (1 + y) ≤ x) :
    y ≤ exp x:= by
  have a0: 0 < (1: ℝ) + y:= by linarith
  have su: 1 + y ≤ exp x:= (Z2 a0).1 r4
  linarith
theorem vgo (x: ℝ): -log⁺ x⁻¹ ≤ log x:= by
  linarith [posLog_sub_posLog_inv (x:= x), posLog_nonneg (x:= x)]
end Real
end
section
namespace Real
end Real
end
section
namespace Real
variable {α E: Type*} [SeminormedAddCommGroup E]
theorem veQ (w: E) :
    Real.log ‖w‖ ≤ Real.log (1 + ‖w‖):= by
  by_cases h0: ‖w‖ = 0
  · simp [h0]
  · have a0: 0 < ‖w‖ := ZV (norm_nonneg w) (Ne.symm h0)
    exact Qk a0 (by linarith [norm_nonneg w])
variable {F: Type*} [NormedAddCommGroup F]
theorem veb {z: F} {r: ℝ} (hz: ‖z‖ ≤ r) :
    0 ≤ Real.log (r * ‖z‖⁻¹):= by
  by_cases d0: z = 0
  · simp [d0]
  · have dw: 0 < ‖z‖ := Qj.2 d0
    have: (1: ℝ) ≤ r * ‖z‖⁻¹ := by
      have: (1: ℝ) ≤ r / ‖z‖ := (X2 dw).2 hz
      simpa [div_eq_mul_inv] using this
    exact Qs this
theorem vcu {z: F} {R: ℝ} (d0: z ≠ 0)
    (hz: ‖z‖ ≤ R) :
    Real.log 2 ≤ Real.log ((2 * R) * ‖z‖⁻¹):= by
  have dw: 0 < ‖z‖ := Qj.2 d0
  have b93: (1: ℝ) ≤ R / ‖z‖ := (X2 dw).2 hz
  have mi: (2: ℝ) ≤ (2 * R) * ‖z‖⁻¹ := by
    have: (2: ℝ) ≤ 2 * (R / ‖z‖):= by nlinarith
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  exact Qk (by norm_num) mi
theorem vdT
    {f: α → E} {r: α → ℝ} {C ρ τ : ℝ} (hC: 0 ≤ C) (hr: ∀ x, 1 ≤ r x) (rb : ρ ≤ τ)
    (d8: ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ ρ)): ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ):= by
  intro x
  refine (d8 x).trans (Qq.2 ?_)
  exact Qa (Za (hr x) rb) hC
theorem ved
    {f: α → E} {r: α → ℝ} {C ρ τ : ℝ} (hC: 0 ≤ C) (hr: ∀ x, 1 ≤ r x) (rb : ρ ≤ τ)
    (b2: ∀ x, Real.log (1 + ‖f x‖) ≤ C * (r x) ^ ρ): ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ):= by
  intro x
  have a6: (r x) ^ ρ ≤ (r x) ^ τ :=
    Za (hr x) rb
  have yc : Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ :=
    (b2 x).trans (Qa a6 hC)
  exact Real.vfD (norm_nonneg (f x)) yc
theorem vca
    {f: α → E} {r: α → ℝ} {C τ : ℝ} (hC: 0 < C) (hτ : 0 ≤ τ)
    (hr: ∀ x, 1 ≤ r x) (d8: ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C' > 0, ∀ x, Real.log (1 + ‖f x‖) ≤ C' * (r x) ^ τ := by
  refine ⟨C + Real.log 2, by
    have yg: 0 ≤ Real.log 2:= Qs (by norm_num)
    linarith, ?_⟩
  intro x
  have hX: (1: ℝ) ≤ (r x) ^ τ := Xo (hr x) hτ
  have hB: 0 ≤ C * (r x) ^ τ :=
    Qm hC.le (Ql (Qc zero_le_one (hr x)) _)
  have b2 :
      Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ + Real.log 2 :=
    Real.vdP (norm_nonneg _) hB (d8 x)
  have bm: 0 ≤ Real.log 2:= Qs (by norm_num)
  nlinarith [b2, hX, bm]
theorem vdc
    {f: α → E} {r: α → ℝ} {τ : ℝ} {n: ℕ} (hr: ∀ x, 1 ≤ r x) (hτn: τ < (n: ℝ))
    (d8: ∃ C > 0, ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C > 0, ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ n):= by
  rcases d8 with ⟨C, d4, hC⟩
  have wt :
      ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ (n: ℝ)) :=
    vdT
      (f:= f) (r:= r) d4.le hr (Qg hτn) hC
  refine ⟨C, d4, ?_⟩
  intro x
  have a6: (r x) ^ (n: ℝ) = (r x) ^ n:= Real.rpow_natCast (r x) n
  simpa [a6] using wt x
theorem vcx {x r: ℝ} (hx: 0 ≤ x)
    (hr: r ≤ 2 * max x 1):  1 + r ≤ 3 * (1 + x):= by
  have x2: max x 1 ≤ 1 + x:= max_le_iff.2 ⟨by linarith, by linarith⟩
  nlinarith
theorem vdw
    {A B x y τ : ℝ} (hA: 0 ≤ A) (hB: 0 ≤ B) (hx: 0 ≤ x) (hy: 0 ≤ y)
    (hτ : 0 ≤ τ) (r4: x ≤ B * y): Real.exp (A * x ^ τ) ≤ Real.exp ((A * B ^ τ) * y ^ τ):= by
  refine Qq.2 ?_
  have a6: x ^ τ ≤ (B * y) ^ τ := Q7 hx r4 hτ
  have d7: (B * y) ^ τ = B ^ τ * y ^ τ := by
    simpa using (QM (x:= B) (y:= y) (z:= τ) hB hy)
  simpa [mul_assoc] using Qa (a6.trans_eq d7) hA
theorem vaG {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ τ : ℝ, ρ < τ ∧ τ < (Nat.floor ρ + 1: ℝ) ∧ 0 ≤ τ ∧ Nat.floor τ = Nat.floor ρ := by
  set m: ℕ := Nat.floor ρ
  set τ : ℝ := (ρ + (m + 1: ℝ)) / 2
  have hm: ρ < (m + 1: ℝ):= by simpa [m] using Zl (a:= ρ)
  have hτ : ρ < τ := by dsimp [τ]; linarith
  have f6: τ < (m + 1: ℝ):= by dsimp [τ]; linarith
  have hτ_nonneg: 0 ≤ τ := Qc hρ (Qg hτ)
  have g2 : Nat.floor τ = m:= by
    have pj : (m: ℝ) ≤ τ := Qc (ZQ hρ) (Qg hτ)
    have jq: τ < (m: ℝ) + 1:= by simpa [add_assoc, add_comm, add_left_comm] using f6
    exact (Wv hτ_nonneg).2 ⟨pj, jq⟩
  exact ⟨τ, hτ, by simpa [m] using f6, hτ_nonneg, by simpa [m] using g2⟩
open Metric Complex
theorem vcJ {f: ℂ → ℂ} {C ρ R: ℝ}
    (hC: ∀ z: ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {z: ℂ}
    (hz: z ∈ sphere (0: ℂ) |R|): log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
  have g9: ‖z‖ = |R| := by
    simpa [X7, dist_zero_right] using hz
  simpa [g9] using Qc (veQ (f z)) (hC z)
end Real
end
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
theorem vdM {f: ℂ → ℂ} {ρ C: ℝ} (hf: Differentiable ℂ f)
    (hC: ∀ z: ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R: ℝ} (s2: 0 < R) :
    logCounting (divisor f (Set.univ: Set ℂ)) R
      ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR: R ≠ 0:= QI s2
  have b8 :=
    vbp (f:= f) hf hR
  have iv: MeromorphicOn f (sphere (0: ℂ) |R|):= by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have a79: CircleIntegrable (λ z: ℂ ↦ log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm iv
  have z9: ∀ z ∈ sphere (0: ℂ) |R|,
      log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
    intro z hz
    exact vcJ hC hz
  have ab :
      circleAverage (λ z: ℂ ↦ log ‖f z‖) 0 R ≤ C * (1 + |R|) ^ ρ :=
    circleAverage_mono_on_of_le_circle (c:= (0: ℂ)) (R:= R)
      (f:= λ z ↦ log ‖f z‖) a79 z9
  calc
    logCounting (divisor f (Set.univ: Set ℂ)) R
        = circleAverage (λ z: ℂ ↦ log ‖f z‖) 0 R
            - log ‖meromorphicTrailingCoeffAt f 0‖ := by
            simpa [top_eq_univ] using b8
    _ ≤ circleAverage (λ z: ℂ ↦ log ‖f z‖) 0 R
          + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          have :
              -log ‖meromorphicTrailingCoeffAt f 0‖
                ≤ |log ‖meromorphicTrailingCoeffAt f 0‖| :=
            neg_le_abs (log ‖meromorphicTrailingCoeffAt f 0‖)
          linarith
    _ ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          nlinarith [ab]
variable {E: Type*} [NormedAddCommGroup E] [ProperSpace E]
theorem vcF {D: locallyFinsupp E ℤ} (f9: 0 ≤ D)
    {R: ℝ} (hR: 1 ≤ R) :
    (log 2) * vbh D R ≤ logCounting D (2 * R):= by
  classical
  have s2: 0 < R:= Qf (by norm_num: (0: ℝ) < 1) hR
  set r: ℝ := 2 * R
  have hrpos: 0 < r:= by dsimp [r]; nlinarith
  let Dr:= toClosedBall r D
  have r1: Set.Finite Dr.support:= Dr.finiteSupport (isCompact_closedBall (0: E) |r|)
  let F: Finset E:= r1.toFinset
  let SR: Finset E :=
    (finiteSupport (toClosedBall R D) (isCompact_closedBall (0: E) |R|)).toFinset
  let S: Finset E:= SR.filter λ z ↦ z ≠ (0: E)
  have vi:     S ⊆ F:= by
    intro z db
    have o4: z ∈ SR:= (QC.1 db).1
    have ao: z ∈ (toClosedBall R D).support:= by
      exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0: E) |R|)).mem_toFinset.1
        o4
    have g3: ‖z‖ ≤ R:= by
      have:= vaz ao
      simpa [Zj s2] using this
    have an: ‖z‖ ≤ |r| := by
      have: ‖z‖ ≤ r:= Qc g3 (by dsimp [r]; nlinarith)
      simpa [Zj hrpos] using this
    have rn: z ∈ D.support:= vdo ao
    have: z ∈ Dr.support:= by
      simpa [Dr] using
        vaX (D:= D) (r:= r) rn an
    exact r1.mem_toFinset.2 this
  have bl           :
      logCounting D r
        = (F.sum λ z ↦ (Dr z: ℝ) * log (r * ‖z‖⁻¹)) + (D 0: ℝ) * log r:= by
    have xa: Function.support (λ z ↦ (Dr z: ℝ) * log (r * ‖z‖⁻¹)) ⊆ F:= by
      intro z hz
      have: Dr z ≠ 0:= by
        by_contra h0
        simp [QG, h0] at hz
      have: z ∈ Dr.support:= by simpa [QG] using this
      exact r1.mem_toFinset.2 this
    simp [logCounting, Dr, r,
      finsum_eq_sum_of_support_subset (f:= λ z ↦ (Dr z: ℝ) * log (r * ‖z‖⁻¹)) (s:= F) xa]
  have c8      :
      (log 2) * (S.sum λ z ↦ (D z: ℝ))
        ≤ F.sum (λ z ↦ (Dr z: ℝ) * log (r * ‖z‖⁻¹)):= by
    have ar:           ∀ z ∈ F, 0 ≤ (Dr z: ℝ) * log (r * ‖z‖⁻¹):= by
      intro z rm
      have ge: z ∈ Dr.support:= r1.mem_toFinset.1 rm
      have vy: 0 ≤ Dr z:= by
        have a83 : 0 ≤ D z:= f9 z
        have nm: Dr z = D z :=
          vaO (vaz ge)
        simpa [nm] using a83
      have b2: 0 ≤ log (r * ‖z‖⁻¹):= by
        have n3: ‖z‖ ≤ r:= by
          have a5:= vaz ge
          simpa [Zj hrpos] using a5
        exact veb n3
      exact Qm (by exact_mod_cast vy) b2
    have si     :
        S.sum (λ z ↦ (Dr z: ℝ) * log (r * ‖z‖⁻¹))
          ≤ F.sum (λ z ↦ (Dr z: ℝ) * log (r * ‖z‖⁻¹)) :=
      Finset.sum_le_sum_of_subset_of_nonneg vi (by
        intro z rm _; exact ar z rm)
    have kd:       ∀ z ∈ S, (log 2) * (D z: ℝ) ≤ (Dr z: ℝ) * log (r * ‖z‖⁻¹):= by
      intro z db
      have d0: z ≠ (0: E):= (QC.1 db).2
      have g3:           ‖z‖ ≤ R:= by
        have o4: z ∈ SR:= (QC.1 db).1
        have rl: z ∈ (toClosedBall R D).support:= by
          exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0: E) |R|)).mem_toFinset.1
            o4
        have a5:= vaz rl
        simpa [Zj s2] using a5
      have m7: log 2 ≤ log (r * ‖z‖⁻¹):= by
        simpa [r] using vcu d0 g3
      have n7: 0 ≤ D z:= f9 z
      have cm: z ∈ closedBall (0: E) |r| := by
        have: ‖z‖ ≤ r:= Qc g3 (by dsimp [r]; nlinarith)
        simpa [mem_closedBall, dist_zero_right, Zj hrpos] using this
      have nm: Dr z = D z:= by
        have dx: ‖z‖ ≤ |r| := by
          simpa [mem_closedBall, dist_zero_right] using cm
        simpa [Dr] using vaO (D:= D) (r:= r) (z:= z) dx
      have: (log 2) * (D z: ℝ) ≤ (log (r * ‖z‖⁻¹)) * (D z: ℝ) :=
        Qb m7 (by exact_mod_cast n7)
      simpa [nm, mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (log 2) * (S.sum λ z ↦ (D z: ℝ))
          = S.sum (λ z ↦ (log 2) * (D z: ℝ)):= by simp [QO]
      _ ≤ S.sum (λ z ↦ (Dr z: ℝ) * log (r * ‖z‖⁻¹)) :=
        Qt λ z hz ↦ kd z hz
      _ ≤ F.sum (λ z ↦ (Dr z: ℝ) * log (r * ‖z‖⁻¹)):= si
  have y3: 0 ≤ (D 0: ℝ) * log r:= by
    have dt: 0 ≤ D 0:= f9 0
    have ye: 0 ≤ log r:= Qs (by nlinarith [hR])
    exact Qm (by exact_mod_cast dt) ye
  have: (log 2) * (S.sum λ z ↦ (D z: ℝ)) ≤ logCounting D r:= by
    rw [bl]
    nlinarith [c8, y3]
  simpa [vbh, r, S, SR] using this
theorem vcO {f: ℂ → ℂ} {ρ C: ℝ}
    (hf: Differentiable ℂ f)
    (hC: ∀ z: ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R: ℝ} (hR: 1 ≤ R) :
    vbh (divisor f (Set.univ: Set ℂ)) R
      ≤ (C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖|) / log 2:= by
  have s2: 0 < R:= Qf (by norm_num: (0: ℝ) < 1) hR
  have s6: 0 < log 2:= Wn (by norm_num: (1: ℝ) < 2)
  have fb   :
      (log 2) * vbh (divisor f (Set.univ: Set ℂ)) R
        ≤ logCounting (divisor f (Set.univ: Set ℂ)) (2 * R) :=
    vcF
      (D:= divisor f (Set.univ: Set ℂ))
      (ZR
        (hf.differentiableOn.analyticOnNhd isOpen_univ)) hR
  have a24  :
      logCounting (divisor f (Set.univ: Set ℂ)) (2 * R)
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    have a87: 0 < 2 * R:= by nlinarith [s2]
    simpa using vdM (f:= f) (ρ := ρ) (C:= C) hf hC
      (R:= 2 * R) a87
  have a1   :
      (log 2) * vbh (divisor f (Set.univ: Set ℂ)) R
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| :=
    fb.trans a24
  have ew    :
      vbh (divisor f (Set.univ: Set ℂ)) R * log 2
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using a1
  exact (le_div_iff₀ s6).2 ew
end Function.locallyFinsuppWithin
end
section
open Set
variable {E: Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem Differentiable.divisor_nonneg {f: ℂ → E} (hf: Differentiable ℂ f) :
    0 ≤ MeromorphicOn.divisor f (univ: Set ℂ) :=
  ZR (hf.differentiableOn.analyticOnNhd isOpen_univ)
end
section
noncomputable section
open scoped BigOperators
open Filter
namespace Real
lemma vgi {x: ℝ} (hx: 1 ≤ x) :
    (2: ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) ≤ x:= by
  have a2: 0 < x:= Qf (by norm_num: (0: ℝ) < 1) hx
  have m0: 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (b:= (2: ℝ)) (by norm_num: (1: ℝ) < 2) hx
  have it: (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x:= by
    simpa using (ZQ m0)
  exact (Real.le_logb_iff_rpow_le (b:= (2: ℝ))
    (x:= (⌊Real.logb 2 x⌋₊ : ℝ)) (y:= x)
    (by norm_num: (1: ℝ) < 2) a2).1 it
lemma veH {x: ℝ} (hx: 1 ≤ x) :
    x < (2: ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1):= by
  have a2: 0 < x:= Qf (by norm_num: (0: ℝ) < 1) hx
  have c0: Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1:= by
    simpa using (Zl (Real.logb 2 x))
  exact (Real.logb_lt_iff_lt_rpow (b:= (2: ℝ)) (x:= x)
    (y:= (⌊Real.logb 2 x⌋₊ : ℝ) + 1)
    (by norm_num: (1: ℝ) < 2) a2).1 c0
lemma vfO {r0 x: ℝ} {k: ℕ} (a8: 0 < r0) (hx: r0 ≤ x)
    (hk: ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    r0 * (2: ℝ) ^ (k: ℝ) ≤ x:= by
  have k7: r0 ≠ 0:= QI a8
  have g0: (1: ℝ) ≤ x / r0:= by
    have: r0 / r0 ≤ x / r0:= Qp hx a8.le
    simpa [k7] using this
  have a4: (2: ℝ) ^ (k: ℝ) ≤ x / r0:= by
    have:= Real.vgi (x:= x / r0) g0
    simpa [hk] using this
  have:= Qa a4 a8.le
  have jx: r0 * (x / r0) = x:= by
    field_simp [k7]
  simpa [mul_assoc, jx] using this
lemma vfS {r0 x: ℝ} {k: ℕ} (a8: 0 < r0) (hx: r0 ≤ x)
    (hk: ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    x ≤ r0 * (2: ℝ) ^ ((k: ℝ) + 1):= by
  have k7: r0 ≠ 0:= QI a8
  have g0: (1: ℝ) ≤ x / r0:= by
    have: r0 / r0 ≤ x / r0:= Qp hx a8.le
    simpa [k7] using this
  have c0: x / r0 < (2: ℝ) ^ ((k: ℝ) + 1):= by
    have:= Real.veH (x:= x / r0) g0
    simpa [hk] using this
  have:= Q1 c0 a8
  have jx: r0 * (x / r0) = x:= by
    field_simp [k7]
  exact Qg (by simpa [mul_assoc, jx] using this)
lemma vgu (A: ℝ) :
    ∃ k0: ℕ, ∀ n ≥ k0, A ≤ (2: ℝ) ^ n:= by
  have ea: Tendsto (λ n: ℕ ↦ (2: ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (r:= (2: ℝ)) (by norm_num: (1: ℝ) < 2)
  exact eventually_atTop.1 ((tendsto_atTop.1 ea) A)
lemma vcN
    {r0: ℝ} {k0 kk: ℕ} (a8: 0 < r0)
    (di: ∀ n ≥ k0, (1 / r0: ℝ) ≤ (2: ℝ) ^ n) (tk: k0 ≤ kk + 1) :
    (1: ℝ) ≤ r0 * (2: ℝ) ^ ((kk: ℝ) + 1):= by
  have k7: r0 ≠ 0:= QI a8
  have ks: (1 / r0: ℝ) ≤ (2: ℝ) ^ (kk + 1):= di (kk + 1) tk
  have o9:        (1 / r0: ℝ) ≤ (2: ℝ) ^ ((kk: ℝ) + 1):= by
    have b5:    (2: ℝ) ^ ((kk: ℝ) + 1) = (2: ℝ) ^ (kk + 1):= by
      calc
        (2: ℝ) ^ ((kk: ℝ) + 1) = (2: ℝ) ^ ((kk + 1: ℕ): ℝ):= by
          simp [Nat.cast_add, Nat.cast_one]
        _ = (2: ℝ) ^ (kk + 1):= by
          simpa using (Real.rpow_natCast (2: ℝ) (kk + 1))
    simpa [b5] using ks
  have: (r0 * (1 / r0): ℝ) ≤ r0 * (2: ℝ) ^ ((kk: ℝ) + 1) :=
    Qa o9 a8.le
  simpa [one_div, k7, mul_assoc] using this
lemma vcZ {r0 ρ : ℝ} (k: ℕ)
    (a8: 0 < r0) (hρ : 0 ≤ ρ) :
    (1 + |2 * (r0 * (2: ℝ) ^ ((k: ℝ) + 1))|) ^ ρ
      ≤ (1 + 4 * r0) ^ ρ * ((2: ℝ) ^ ρ) ^ k:= by
  let Rk: ℝ := r0 * (2: ℝ) ^ ((k: ℝ) + 1)
  have a75  : |2 * Rk| = 4 * r0 * (2: ℝ) ^ (k: ℝ):= by
    have b3: 0 ≤ (2: ℝ) * Rk:= by
      have: 0 ≤ Rk:= by
        dsimp [Rk]
        exact Qm a8.le (Qg (Qv (by norm_num) _))
      nlinarith
    have a1:   (2: ℝ) * Rk = 4 * r0 * (2: ℝ) ^ (k: ℝ):= by
      dsimp [Rk]
      calc
        (2: ℝ) * (r0 * (2: ℝ) ^ ((k: ℝ) + 1))
            = (2 * r0) * (2: ℝ) ^ ((k: ℝ) + 1):= by ring
        _ = (2 * r0) * ((2: ℝ) ^ (k: ℝ) * (2: ℝ) ^ (1: ℝ)):= by
              simp [Zf, mul_assoc]
        _ = (2 * r0) * ((2: ℝ) ^ (k: ℝ) * 2):= by simp [ZG]
        _ = 4 * r0 * (2: ℝ) ^ (k: ℝ):= by ring
    calc
      |2 * Rk| = 2 * Rk:= Q5 b3
      _ = 4 * r0 * (2: ℝ) ^ (k: ℝ):= a1
  have e9    :
      (1 + |2 * Rk|) ≤ (1 + 4 * r0) * (2: ℝ) ^ (k: ℝ):= by
    have h1: (1: ℝ) ≤ (2: ℝ) ^ (k: ℝ):= by
      have: (1: ℝ) ≤ (2: ℝ) ^ (k: ℕ):= by
        simpa using (one_le_pow₀ (by norm_num: (1: ℝ) ≤ (2: ℝ)))
      simpa [Real.rpow_natCast] using this
    have h9 :
        1 + |2 * Rk| ≤ (2: ℝ) ^ (k: ℝ) + (4 * r0) * (2: ℝ) ^ (k: ℝ):= by
      rw [a75]
      simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        (Ws h1 ((4 * r0) * (2: ℝ) ^ (k: ℝ)))
    have f3   :
        (2: ℝ) ^ (k: ℝ) + (4 * r0) * (2: ℝ) ^ (k: ℝ)
          = (1 + 4 * r0) * (2: ℝ) ^ (k: ℝ):= by
      ring
    exact h9.trans (QA f3)
  have t9: 0 ≤ (1 + |2 * Rk|):= by linarith [Z7 (2 * Rk)]
  have :
      (1 + |2 * Rk|) ^ ρ ≤ ((1 + 4 * r0) * (2: ℝ) ^ (k: ℝ)) ^ ρ :=
    Q7 t9 e9 hρ
  have d7     :
      ((1 + 4 * r0) * (2: ℝ) ^ (k: ℝ)) ^ ρ
        = (1 + 4 * r0) ^ ρ * ((2: ℝ) ^ (k: ℝ)) ^ ρ := by
    have h1: 0 ≤ (1 + 4 * r0):= by nlinarith [a8.le]
    have h2: 0 ≤ (2: ℝ) ^ (k: ℝ) :=
      Qg (Qv (by norm_num) _)
    simpa using (QM h1 h2 (z:= ρ))
  have a6:   ((2: ℝ) ^ (k: ℝ)) ^ ρ = ((2: ℝ) ^ ρ) ^ k:= by
    have i0: (0: ℝ) ≤ 2:= by norm_num
    calc
      ((2: ℝ) ^ (k: ℝ)) ^ ρ = (2: ℝ) ^ ((k: ℝ) * ρ):= by
        simp [Xc]
      _ = ((2: ℝ) ^ ρ) ^ (k: ℝ):= by
        simpa [mul_comm] using
          (Xc (x:= (2: ℝ)) (y:= ρ) (z:= (k: ℝ)) i0)
      _ = ((2: ℝ) ^ ρ) ^ k:= by
        simp [Real.rpow_natCast]
  calc
    (1 + |2 * (r0 * (2: ℝ) ^ ((k: ℝ) + 1))|) ^ ρ
        = (1 + |2 * Rk|) ^ ρ := by rfl
    _ ≤ ((1 + 4 * r0) * (2: ℝ) ^ (k: ℝ)) ^ ρ := this
    _ = (1 + 4 * r0) ^ ρ * ((2: ℝ) ^ (k: ℝ)) ^ ρ := d7
    _ = (1 + 4 * r0) ^ ρ * ((2: ℝ) ^ ρ) ^ k:= by
      simpa [mul_assoc] using congrArg (λ t ↦ (1 + 4 * r0) ^ ρ * t) a6
lemma vdg {α : Type*} [Fintype α] {a: α → ℝ}
    {R τ : ℝ} (hR: 0 < R) (hτ : 0 < τ) (p9: ∀ x, 0 ≤ a x)
    (nb: ∀ x, R ≤ a x) :
    (∑' x: α, (a x)⁻¹ ^ τ) ≤ (Fintype.card α : ℝ) * (R⁻¹ ^ τ):= by
  have c8 :
      (∑ x: α, (a x)⁻¹ ^ τ) ≤ ∑ _x: α, R⁻¹ ^ τ := by
    refine Qt ?_
    intro x _hx
    have c1: (a x)⁻¹ ≤ R⁻¹ := by
      simpa using (inv_anti₀ hR (nb x))
    exact Q7 (QH.2 (p9 x)) c1 hτ.le
  simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_comm] using c8
lemma vdN (r0 τ : ℝ) (k: ℕ) (a8: 0 ≤ r0) :
    (r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ =
      (r0⁻¹ : ℝ) ^ τ * ((2: ℝ) ^ (-τ)) ^ k:= by
  have n9: 0 ≤ (2: ℝ) ^ (k: ℝ) :=
    Qg (Qv (by norm_num: (0: ℝ) < 2) _)
  calc
    (r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ =
        (r0 * (2: ℝ) ^ (k: ℝ)) ^ (-τ):= by
      simpa using (X6 (r0 * (2: ℝ) ^ (k: ℝ)) τ).symm
    _ = r0 ^ (-τ) * (((2: ℝ) ^ (k: ℝ)) ^ (-τ)):= by
      simpa using (QM a8 n9 (z:= -τ))
    _ = (r0⁻¹ : ℝ) ^ τ * ((2: ℝ) ^ (-τ)) ^ k:= by
      have a38 : r0 ^ (-τ) = (r0⁻¹ : ℝ) ^ τ := by
        simp [X6]
      have h2' : ((2: ℝ) ^ (k: ℝ)) ^ (-τ) = ((2: ℝ) ^ (-τ)) ^ k:= by
        have i0: (0: ℝ) ≤ (2: ℝ):= by norm_num
        calc
          ((2: ℝ) ^ (k: ℝ)) ^ (-τ) = (2: ℝ) ^ ((k: ℝ) * (-τ)):= by
            exact (Xc (x:= (2: ℝ)) (y:= (k: ℝ)) (z:= -τ)
              i0).symm
          _ = (2: ℝ) ^ ((-τ) * (k: ℝ)):= by ring_nf
          _ = ((2: ℝ) ^ (-τ)) ^ (k: ℝ):= by
            exact Xc (x:= (2: ℝ)) (y:= -τ) (z:= (k: ℝ)) i0
          _ = ((2: ℝ) ^ (-τ)) ^ k:= by
            simp [Real.rpow_natCast]
      calc
        r0 ^ (-τ) * (((2: ℝ) ^ (k: ℝ)) ^ (-τ))
            = (r0⁻¹ : ℝ) ^ τ * (((2: ℝ) ^ (k: ℝ)) ^ (-τ)):= by
              rw [a38]
        _ = (r0⁻¹ : ℝ) ^ τ * ((2: ℝ) ^ (-τ)) ^ k:= by
              rw [h2']
lemma vfQ (ρ τ : ℝ) :
    (2: ℝ) ^ (ρ - τ) = (2: ℝ) ^ ρ * (2: ℝ) ^ (-τ):= by
  have zy: (0: ℝ) < (2: ℝ):= by norm_num
  calc
    (2: ℝ) ^ (ρ - τ) = (2: ℝ) ^ (ρ + (-τ)):= by ring_nf
    _ = (2: ℝ) ^ ρ * (2: ℝ) ^ (-τ):= by
      simp [Zf zy]
lemma veW (ρ τ : ℝ) (k: ℕ) :
    ((2: ℝ) ^ (ρ - τ)) ^ k =
      ((2: ℝ) ^ ρ) ^ k * (((2: ℝ) ^ (-τ)) ^ k):= by
  simp [vfQ, mul_pow]
lemma vfv (C L M r0 ρ τ : ℝ) (k: ℕ) (a8: 0 ≤ r0) :
    ((C / L) * (M * ((2: ℝ) ^ ρ) ^ k)) *
        ((r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ)
      = (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2: ℝ) ^ (ρ - τ)) ^ k:= by
  have ox      :
      (r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ =
        (r0⁻¹ : ℝ) ^ τ * (((2: ℝ) ^ (-τ)) ^ k) :=
    vdN r0 τ k a8
  rw [ox, veW]
  ac_rfl
lemma vfd (C L r0 τ : ℝ) (k: ℕ) (a8: 0 ≤ r0) :
    (C / L) * ((r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ)
      ≤ (((C / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2: ℝ) ^ (-τ)) ^ k:= by
  rw [vdN r0 τ k a8]
  have us: C / L ≤ C / L + 1:= by linarith
  have z6: 0 ≤ (r0⁻¹ : ℝ) ^ τ :=
    Ql (QH.2 a8) _
  have a1   :
      (C / L) * ((r0⁻¹ : ℝ) ^ τ)
        ≤ ((C / L) + 1) * ((r0⁻¹ : ℝ) ^ τ) :=
    Qb us z6
  have az: 0 ≤ ((2: ℝ) ^ (-τ)) ^ k :=
    QQ (Qg (Qv (by norm_num: (0: ℝ) < 2) _)) _
  have:= Qb a1 az
  simpa [mul_assoc, mul_left_comm, mul_comm] using this
lemma vdp {C L M X T Ctrail r0 ρ τ : ℝ} {k: ℕ}
    (hL: 0 < L) (hC: 0 ≤ C) (a8: 0 ≤ r0)
    (hX: X ≤ M * ((2: ℝ) ^ ρ) ^ k)
    (hT: T ≤ ((C * X + Ctrail) / L) * ((r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ)) :
    T ≤ (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2: ℝ) ^ (ρ - τ)) ^ k
        + (((Ctrail / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2: ℝ) ^ (-τ)) ^ k:= by
  have a1: C * X ≤ C * (M * ((2: ℝ) ^ ρ) ^ k) :=
    Qa hX hC
  have eu: C * X + Ctrail ≤ C * (M * ((2: ℝ) ^ ρ) ^ k) + Ctrail :=
    Q6 a1 le_rfl
  have a3 :
      (C * X + Ctrail) / L ≤ (C * (M * ((2: ℝ) ^ ρ) ^ k) + Ctrail) / L :=
    Qp eu hL.le
  have n9: 0 ≤ (2: ℝ) ^ (k: ℝ) :=
    Qg (Qv (by norm_num: (0: ℝ) < 2) (k: ℝ))
  have ee: 0 ≤ r0 * (2: ℝ) ^ (k: ℝ) :=
    Qm a8 n9
  have x6: 0 ≤ ((r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ) :=
    Ql (QH.2 ee) τ
  have ew :=
    Qb a3 x6
  have y1      :
      ((C * (M * ((2: ℝ) ^ ρ) ^ k) + Ctrail) / L) *
          ((r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ)
        =
        ((C / L) * (M * ((2: ℝ) ^ ρ) ^ k)) *
            ((r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ)):= by
    let Y: ℝ := (r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ
    have :
        ((C * (M * ((2: ℝ) ^ ρ) ^ k) + Ctrail) / L) * Y
          = ((C / L) * (M * ((2: ℝ) ^ ρ) ^ k)) * Y
            + ((Ctrail / L) * Y):= by
      ring
    simpa [Y]
  have kq   :
      T ≤ ((C / L) * (M * ((2: ℝ) ^ ρ) ^ k)) *
            ((r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2: ℝ) ^ (k: ℝ))⁻¹ ^ τ)) :=
    hT.trans (ew.trans_eq y1)
  have hA:= QA (vfv C L M r0 ρ τ k a8)
  have hB:= vfd Ctrail L r0 τ k a8
  exact kq.trans (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using Q6 hA hB)
lemma vfU (A B q qσ : ℝ) (k k0: ℕ) :
    A * q ^ (k + k0) + B * qσ ^ (k + k0)
      = (A * q ^ k0) * q ^ k + (B * qσ ^ k0) * qσ ^ k:= by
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
noncomputable def vay (f: ℂ → ℂ) (R: ℝ): ℝ :=
  Function.locallyFinsuppWithin.vbh (MeromorphicOn.divisor f (Set.univ: Set ℂ)) R
lemma vdE {f: ℂ → ℂ} {ρ C: ℝ}
    (hf: Differentiable ℂ f)
    (hC: ∀ z: ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    {R: ℝ} (hR: 1 ≤ R) :
    vay f R
      ≤ (C * (1 + |2 * R|) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) /
          Real.log 2:= by
  simpa [vay] using
    (Function.locallyFinsuppWithin.vcO
      (f:= f) (ρ := ρ) (C:= C) hf hC hR)
lemma vcV {f: ℂ → ℂ}
    (hf: Differentiable ℂ f) (hnot: ∃ z: ℂ, f z ≠ 0) :
    ∃ r0: ℝ, 0 < r0 ∧
      ∀ p: vab f (Set.univ: Set ℂ), r0 ≤ ‖vaa p‖ := by
  classical
  set U: Set ℂ := (Set.univ: Set ℂ)
  set D: Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have f9: 0 ≤ D:= by
    simpa [D, U] using (Differentiable.divisor_nonneg (f:= f) hf)
  have j0:    ∀ p: vab f U, f (vaa p) = 0:= by
    intro p
    set z: ℂ := vaa p
    have sv:     meromorphicOrderAt f z ≠ ⊤ := by
      have ro: AnalyticAt ℂ f z:= hf.analyticAt z
      have hzA: analyticOrderAt f z ≠ ⊤ :=
        vak (f:= f) (hf:= hf) hnot (z:= z)
      intro s4
      have hm: meromorphicOrderAt f z = (analyticOrderAt f z).map (↑) :=
        ro.meromorphicOrderAt_eq (𝕜 := ℂ)
      cases h: analyticOrderAt f z with
      | top =>
          exact hzA (by simp [h])
      | coe n =>
          have: (analyticOrderAt f z).map (↑) ≠ (⊤ : WithTop ℤ):= by
            simp [h]
          exact this (by simpa [hm] using s4)
    have bg: MeromorphicOn f U:= by
      intro w hw; exact (hf.analyticAt w).meromorphicAt
    have a3: MeromorphicOn.divisor f U z = (meromorphicOrderAt f z).untop₀ := by
      simpa [U] using (Z3 (f:= f) (U:= U) (z:= z) bg (by aesop))
    have vy: MeromorphicOn.divisor f U z ≠ 0:= by
      have wk: z ∈ (MeromorphicOn.divisor f U).support:= by
        simp [z]
      simpa [QG] using wk
    have xl:    (0: ℤ) < (meromorphicOrderAt f z).untop₀ := by
      have a58: 0 ≤ (meromorphicOrderAt f z).untop₀ := by
        have: 0 ≤ MeromorphicOn.divisor f U z:= by
          simpa [D, U, z] using f9 z
        simpa [a3] using this
      have me: (meromorphicOrderAt f z).untop₀ ≠ 0:= by
        simpa [a3] using vy
      exact ZV a58 (by simpa [eq_comm] using me)
    have a0: (0: WithTop ℤ) < meromorphicOrderAt f z:= by
      have: (0: WithTop ℤ) < ((meromorphicOrderAt f z).untop₀ : WithTop ℤ) :=
        Wg.2 xl
      simpa [WithTop.coe_untop₀_of_ne_top sv] using this
    have au: Tendsto f (𝓝[≠] z) (𝓝 (0: ℂ)) :=
      tendsto_zero_of_meromorphicOrderAt_pos (f:= f) (x:= z) a0
    have um: ContinuousAt f z:= (hf z).continuousAt
    have sd: Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
      (um.tendsto.mono_left (nhdsWithin_le_nhds: 𝓝[≠] z ≤ 𝓝 z))
    exact ZY sd au
  by_cases h0: f 0 = 0
  · have dt:  D 0 ≠ 0:= by
      have tc: MeromorphicAt f (0: ℂ):= (hf.analyticAt 0).meromorphicAt
      have ph:      meromorphicOrderAt f (0: ℂ) ≠ ⊤ := by
        have q6: analyticOrderAt f (0: ℂ) ≠ ⊤ :=
          vak (f:= f) (hf:= hf) hnot (z:= 0)
        intro s4
        have hm: meromorphicOrderAt f (0: ℂ) = (analyticOrderAt f (0: ℂ)).map (↑) :=
          (hf.analyticAt 0).meromorphicOrderAt_eq (𝕜 := ℂ)
        cases h: analyticOrderAt f (0: ℂ) with
        | top => exact absurd h q6
        | coe n =>
            have: (analyticOrderAt f (0: ℂ)).map (↑) ≠ (⊤ : WithTop ℤ):= by
              simp [h]
            exact this (by simpa [hm] using s4)
      have au: Tendsto f (𝓝[≠] (0: ℂ)) (𝓝 (0: ℂ)):= by
        have bs: ContinuousAt f (0: ℂ):= (hf 0).continuousAt
        have: Tendsto f (𝓝 (0: ℂ)) (𝓝 (0: ℂ)):= by simpa [h0] using bs.tendsto
        exact this.mono_left (nhdsWithin_le_nhds: 𝓝[≠] (0: ℂ) ≤ 𝓝 (0: ℂ))
      have xn: (0: WithTop ℤ) < meromorphicOrderAt f (0: ℂ) :=
        (tendsto_zero_iff_meromorphicOrderAt_pos tc).1 au
      have sp : (0: ℤ) < (meromorphicOrderAt f (0: ℂ)).untop₀ := by
        have: (0: WithTop ℤ) < ((meromorphicOrderAt f (0: ℂ)).untop₀ : WithTop ℤ):= by
          simpa [WithTop.coe_untop₀_of_ne_top ph] using xn
        simpa using (Wg.1 this)
      have zb:    D 0 = (meromorphicOrderAt f (0: ℂ)).untop₀ := by
        have bg: MeromorphicOn f U:= by
          intro w hw; exact (hf.analyticAt w).meromorphicAt
        simpa [D, U] using
          (Z3                          (f:= f) (U:= U) (z:= (0: ℂ))
            bg (by aesop))
      exact by
        have: (meromorphicOrderAt f (0: ℂ)).untop₀ ≠ 0:= QI sp
        simpa [zb] using this
    have xz: (0: ℂ) ∈ D.support:= by
      simp [QG, dt]
    have zd: IsDiscrete D.support:= by
      simpa [D] using (D.discreteSupport)
    rcases Metric.exists_ball_inter_eq_singleton_of_mem_discrete zd xz with ⟨r0, a7, a8⟩
    refine ⟨r0, a7, ?_⟩
    intro p
    have hp: vaa p ∈ D.support:= by
      simp [D, vbm (f:= f) (U:= U) p]
    have ma: vaa p ∉ Metric.ball (0: ℂ) r0:= by
      intro j1
      have: vaa p ∈ Metric.ball (0: ℂ) r0 ∩ D.support:= ⟨j1, hp⟩
      have: vaa p ∈ ({(0: ℂ)} : Set ℂ):= by simp [a8] at this
      have: vaa p = 0:= by simp [QS] at this
      exact (vao p) this
    have: r0 ≤ ‖vaa p‖ := by
      have: ¬ ‖vaa p‖ < r0:= by
        intro c0
        exact ma (by simpa [QT, dist_zero_right] using c0)
      exact ZN this
    exact this
  · have bs: ContinuousAt f (0: ℂ):= (hf 0).continuousAt
    have d5: ∀ᶠ z in 𝓝 (0: ℂ), f z ≠ 0:= bs.eventually_ne h0
    rcases ZZ.1 d5 with ⟨r0, a7, a8⟩
    refine ⟨r0, a7, ?_⟩
    intro p
    have: ¬ ‖vaa p‖ < r0:= by
      intro c0
      have rh: vaa p ∈ Metric.ball (0: ℂ) r0:= by
        simpa [QT, dist_zero_right] using c0
      have: f (vaa p) ≠ 0:= a8 rh
      exact this (j0 p)
    exact ZN this
open scoped BigOperators
lemma vdB
    {f: ℂ → ℂ} (hf: Differentiable ℂ f) {R: ℝ} (hR: 0 < R) :
    (Nat.card {p: vab f (Set.univ: Set ℂ) // ‖vaa p‖ ≤ R} : ℝ)
      ≤ vay f R:= by
  set U: Set ℂ := (Set.univ: Set ℂ)
  set D: Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have :
      Fintype {p: vab f U // ‖vaa p‖ ≤ R} := by
    have: Finite {p: vab f U // ‖vaa p‖ ≤ R} := by
      have: Metric.closedBall (0: ℂ) R ⊆ U:= by simp [U]
      simpa using (vaT (f:= f) (U:= U) (B:= R) this)
    exact Fintype.ofFinite _
  have f9: 0 ≤ D:= by
    simpa [D, U] using (Differentiable.divisor_nonneg (f:= f) hf)
  let SR: Finset ℂ :=
    (Function.locallyFinsuppWithin.finiteSupport (Function.locallyFinsuppWithin.toClosedBall R D)
          (isCompact_closedBall (0: ℂ) |R|)).toFinset
  let S: Finset ℂ := SR.filter λ z: ℂ ↦ z ≠ 0
  let T: Type :=
    Σ z: S, Fin (Int.toNat (D z.1))
  let φ :
      {p: vab f U // ‖vaa p‖ ≤ R} → T:= λ p ↦
    let z0: ℂ := vaa p.1
    have gh:        z0 ∈ SR:= by
      have jv: ‖z0‖ ≤ |R| := by
        have: ‖z0‖ ≤ R:= p.2
        simpa [Zj hR] using this
      have co: z0 ∈ (Function.locallyFinsuppWithin.toClosedBall R D).support:= by
        have gg: z0 ∈ D.support:= by
          simp [z0, D]
        exact Function.locallyFinsuppWithin.vaX
          gg jv
      exact (Set.Finite.mem_toFinset
        (Function.locallyFinsuppWithin.finiteSupport
          (Function.locallyFinsuppWithin.toClosedBall R D)
            (isCompact_closedBall (0: ℂ) |R|))).2 co
    have om: z0 ≠ 0:= vao p.1
    have jw: z0 ∈ S:= QC.2 ⟨gh, om⟩
    ⟨⟨z0, jw⟩, by
        simpa [z0, vaa, D] using p.1.1.2⟩
  have qy: Function.Injective φ := by
    intro p q gz
    have hσ := (Sigma.mk.inj_iff).1 gz
    have db: (φ p).1 = (φ q).1:= hσ.1
    have hz: vaa p.1 = vaa q.1:= by
      simpa [φ] using congrArg Subtype.val db
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · exact hz
    · simpa [φ] using hσ.2
  have j9 :
      Fintype.card {p: vab f U // ‖vaa p‖ ≤ R} ≤ Fintype.card T :=
    Xx φ qy
  have qk      :
      (Fintype.card T: ℝ) =
        (S.sum λ z: ℂ ↦ (Int.toNat (D z): ℝ)):= by
    have ni   :
        Fintype.card T = ∑ z: S, Int.toNat (D z.1):= by
      have h1 :
          Fintype.card T = ∑ z: S, Fintype.card (Fin (Int.toNat (D z.1))):= by
        change Fintype.card (Sigma (λ z: S ↦ Fin (Int.toNat (D z.1))))
            = ∑ z: S, Fintype.card (Fin (Int.toNat (D z.1)))
        exact (Fintype.card_sigma (ι := S) (α := λ z: S ↦ Fin (Int.toNat (D z.1))))
      simpa using h1
    have hR :
        (Fintype.card T: ℝ) = ∑ z: S, (Int.toNat (D z.1): ℝ):= by
      exact_mod_cast ni
    have hR' :
        (Fintype.card T: ℝ) = S.attach.sum (λ z: S ↦ (Int.toNat (D z.1): ℝ)):= by
      simpa [Finset.univ_eq_attach] using hR
    calc
      (Fintype.card T: ℝ) = S.attach.sum (λ z: S ↦ (Int.toNat (D z.1): ℝ)):= hR'
      _ = S.sum (λ z: ℂ ↦ (Int.toNat (D z): ℝ)):= by
            simpa using (Finset.sum_attach (s:= S) (f:= λ z: ℂ ↦ (Int.toNat (D z): ℝ)))
  have gn: ∀ z ∈ S, (Int.toNat (D z): ℝ) ≤ (D z: ℝ):= by
    intro z hz
    have n7: 0 ≤ D z:= by simpa [D] using f9 z
    have a80: ((Int.toNat (D z): ℕ): ℤ) = D z:= by
      simpa using (Int.toNat_of_nonneg n7)
    have a81: (Int.toNat (D z): ℝ) = (D z: ℝ):= by
      exact_mod_cast a80
    exact QA a81
  calc
    (Nat.card {p: vab f U // ‖vaa p‖ ≤ R} : ℝ)
        = (Fintype.card {p: vab f U // ‖vaa p‖ ≤ R} : ℝ):= by
          simp [XB]
    _ ≤ (Fintype.card T: ℝ):= by exact_mod_cast j9
    _ = S.sum (λ z: ℂ ↦ (Int.toNat (D z): ℝ)):= qk
    _ ≤ S.sum (λ z: ℂ ↦ (D z: ℝ)):= by
      refine Qt ?_
      intro z hz
      exact gn z hz
    _ = vay f R:= by
      rfl
lemma vbZ
    {f: ℂ → ℂ} (hf: Differentiable ℂ f)
    {s: Set (vab f (Set.univ: Set ℂ))} [Fintype s]
    {R: ℝ} (hR: 0 < R) (hs: ∀ p: s, ‖vaa p.1‖ ≤ R) :
    (Fintype.card s: ℝ) ≤ vay f R:= by
  let Aball: Type :=
    {p: vab f (Set.univ: Set ℂ) // ‖vaa p‖ ≤ R}
  have: Fintype Aball:= by
    have: Finite Aball:= by
      have: Metric.closedBall (0: ℂ) R ⊆ (Set.univ: Set ℂ):= by simp
      simpa [Aball] using
        (vaT (f:= f) (U:= (Set.univ: Set ℂ))
          (B:= R) this)
    exact Fintype.ofFinite _
  have a55: Function.Injective (λ p: s ↦ (⟨p.1, hs p⟩ : Aball)):= by
    intro p q gz
    apply Subtype.ext
    exact congrArg (λ x: Aball ↦ x.1) gz
  have j9: Fintype.card s ≤ Fintype.card Aball :=
    Xx _ a55
  have wd: (Nat.card Aball: ℝ) ≤ vay f R:= by
    simpa [Aball] using vdB (f:= f) hf hR
  calc
    (Fintype.card s: ℝ) ≤ (Fintype.card Aball: ℝ):= by exact_mod_cast j9
    _ = (Nat.card Aball: ℝ):= by simp [XB]
    _ ≤ vay f R:= wd
lemma vbn
    {f: ℂ → ℂ} {r0: ℝ}
    (a7: 0 < r0)
    (a8: ∀ p: vab f (Set.univ: Set ℂ), r0 ≤ ‖vaa p‖)
    {k: ℕ} {p: vab f (Set.univ: Set ℂ)}
    (hp: ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊ = k) :
    ‖vaa p‖ ≤ r0 * (2: ℝ) ^ ((k: ℝ) + 1):= by
  exact Real.vfS (r0:= r0) (x:= ‖vaa p‖)
    a7 (a8 p) hp
lemma vcK
    {f: ℂ → ℂ} {r0: ℝ}
    (a7: 0 < r0)
    (a8: ∀ p: vab f (Set.univ: Set ℂ), r0 ≤ ‖vaa p‖)
    {k: ℕ} {p: vab f (Set.univ: Set ℂ)}
    (hp: ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊ = k) :
    r0 * (2: ℝ) ^ (k: ℝ) ≤ ‖vaa p‖ := by
  exact Real.vfO (r0:= r0) (x:= ‖vaa p‖)
    a7 (a8 p) hp
lemma vbB
    {f: ℂ → ℂ} {r0: ℝ}
    (a7: 0 < r0)
    (a8: ∀ p: vab f (Set.univ: Set ℂ), r0 ≤ ‖vaa p‖)
    (k: ℕ) :
    ({p: vab f (Set.univ: Set ℂ) |
      ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊ = k} : Set _).Finite:= by
  have d2   :
      {p: vab f (Set.univ: Set ℂ) |
        ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊ = k} ⊆
        {p: vab f (Set.univ: Set ℂ) |
          ‖vaa p‖ ≤ r0 * (2: ℝ) ^ ((k: ℝ) + 1)} := by
    intro p hp
    exact vbn a7 a8 hp
  have h8   :
      ({p: vab f (Set.univ: Set ℂ) |
        ‖vaa p‖ ≤ r0 * (2: ℝ) ^ ((k: ℝ) + 1)} : Set _).Finite:= by
    have :
        Metric.closedBall (0: ℂ) (r0 * (2: ℝ) ^ ((k: ℝ) + 1)) ⊆
          (Set.univ: Set ℂ):= by
      simp
    simpa using
      (vat (f:= f) (U:= (Set.univ: Set ℂ))
        (B:= r0 * (2: ℝ) ^ ((k: ℝ) + 1)) this)
  exact h8.subset d2
lemma vbg
    {f: ℂ → ℂ} {ρ τ r0 Cgrow: ℝ}
    (hρ : 0 ≤ ρ) (af: 0 < τ) (hf: Differentiable ℂ f)
    (n8: 0 < Cgrow)
    (ck: ∀ z: ℂ, Real.log (1 + ‖f z‖) ≤ Cgrow * (1 + ‖z‖) ^ ρ)
    (a7: 0 < r0)
    (a8:  ∀ p: vab f (Set.univ: Set ℂ),
      r0 ≤ ‖vaa p‖)
    (k: ℕ) (y9: 1 ≤ r0 * (2: ℝ) ^ ((k: ℝ) + 1)) :
    let kfun: vab f (Set.univ: Set ℂ) → ℕ :=
      λ p ↦ ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊
    let S: Set (vab f (Set.univ: Set ℂ)):= {p | kfun p = k}
    let Ctrail: ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A: ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B: ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    let q: ℝ := (2: ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2: ℝ) ^ (-τ)
    (∑' p: S, ‖vaa p.1‖⁻¹ ^ τ) ≤ A * q ^ k + B * qσ ^ k:= by
  classical
  intro kfun S Ctrail A B q qσ
  let rk: ℝ := r0 * (2: ℝ) ^ (k: ℝ)
  let Rk: ℝ := r0 * (2: ℝ) ^ ((k: ℝ) + 1)
  have df: 0 < rk:= Xy a7 (Qv (by norm_num) _)
  have a32: 0 ≤ rk:= Qg df
  have: Finite S:= by
    simpa [S, kfun] using (vbB
      (f:= f) a7 a8 k).to_subtype
  have: Fintype S:= Fintype.ofFinite S
  have mj: ∀ p: S, ‖vaa p.1‖ ≤ Rk:= by
    intro p
    have io : kfun p.1 = k:= p.2
    simpa [Rk, kfun] using
      vbn (f:= f) a7 a8 io
  have ml: ∀ p: S, rk ≤ ‖vaa p.1‖ := by
    intro p
    have io : kfun p.1 = k:= p.2
    simpa [rk, kfun] using
      vcK (f:= f) a7 a8 io
  have s3       :
      (∑' p: S, ‖vaa p.1‖⁻¹ ^ τ)
        ≤ (Fintype.card S: ℝ) * (rk⁻¹ ^ τ):= by
    exact Real.vdg
      (a:= λ p: S ↦ ‖vaa p.1‖)
      df af (λ _ ↦ norm_nonneg _) ml
  have v0              :
      vay f Rk
        ≤ (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2):= by
    simpa [Ctrail, Rk] using
      (vdE (f:= f) (ρ := ρ) (C:= Cgrow) hf ck
        (R:= Rk) y9)
  have z7 :
      (Fintype.card S: ℝ) ≤ vay f Rk:= by
    have qn: 0 < Rk:= Qf (by norm_num) y9
    exact vbZ (f:= f) hf qn mj
  have sa     :
      (∑' p: S, ‖vaa p.1‖⁻¹ ^ τ)
        ≤ ((Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2)) * (rk⁻¹ ^ τ):= by
    have v6              :
        (Fintype.card S: ℝ) ≤
          (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) :=
      Qc z7 v0
    exact Qc s3 <|
      Qb v6 (Ql (QH.2 a32) τ)
  have el :
      (1 + |2 * Rk|) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2: ℝ) ^ ρ) ^ k:= by
    simpa [Rk] using
      Real.vcZ (r0:= r0) (ρ := ρ) k a7 hρ
  have s6: 0 < Real.log 2:= Wn (by norm_num: (1: ℝ) < 2)
  simpa [A, B, q, qσ, rk, Ctrail, mul_assoc, mul_left_comm, mul_comm] using
    Real.vdp
      (C:= Cgrow) (L:= Real.log 2) (M:= (1 + 4 * r0) ^ ρ)
      (X:= (1 + |2 * Rk|) ^ ρ)
      (T:= ∑' p: S, ‖vaa p.1‖⁻¹ ^ τ)
      (Ctrail:= Ctrail) (r0:= r0) (ρ := ρ) (τ := τ) (k:= k)
      s6 n8.le a7.le el
      (by simpa [rk] using sa)
theorem vaE {f: ℂ → ℂ} {ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf: Differentiable ℂ f) (hnot: ∃ z: ℂ, f z ≠ 0)
    (b7: ∃ C > 0, ∀ z: ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ τ):= by
  rcases b7 with ⟨Cgrow, n8, ck⟩
  have af: 0 < τ := Q3 hρ hτ
  rcases vcV (f:= f) hf hnot with ⟨r0, a7, a8⟩
  have k7: (r0: ℝ) ≠ 0:= QI a7
  let kfun: vab f (Set.univ: Set ℂ) → ℕ :=
    λ p ↦ ⌊Real.logb 2 (‖vaa p‖ / r0)⌋₊
  let S: ℕ → Set (vab f (Set.univ: Set ℂ)) :=
    λ k ↦ {p | kfun p = k}
  have hS: ∀ p: vab f (Set.univ: Set ℂ), ∃! k: ℕ, p ∈ S k:= by
    intro p
    refine ⟨kfun p, ?_, ?_⟩
    · simp [S]
    · intro k hk
      simpa [S] using hk.symm
  have b3: 0 ≤ λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ τ := by
    intro p
    exact Ql (QH.2 (norm_nonneg _)) _
  have cc:           ∀ k: ℕ, Summable λ p: S k ↦ ‖vaa p.1‖⁻¹ ^ τ := by
    intro k
    have: Finite (S k):= by
      simpa [S, kfun] using (vbB
        (f:= f) a7 a8 k).to_subtype
    exact Summable.of_finite
  have u7              :
      Summable λ k: ℕ ↦ ∑' p: S k, ‖vaa p.1‖⁻¹ ^ τ := by
    let q: ℝ := (2: ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2: ℝ) ^ (-τ)
    have gx: 0 ≤ q:= Qg (Qv (by norm_num: (0: ℝ) < 2) _)
    have gy: q < 1 :=
      Xg                                (x:= (2: ℝ)) (by norm_num: (1: ℝ) < 2)
        (sub_neg.2 hτ)
    have ej: 0 ≤ qσ := Qg (Qv (by norm_num: (0: ℝ) < 2) _)
    have ek: qσ < 1 :=
      Xg                                (x:= (2: ℝ)) (by norm_num: (1: ℝ) < 2)
        (by simpa using (neg_neg_of_pos af))
    have pp: Summable (λ k: ℕ ↦ q ^ k) :=
      Zc gx gy
    have mn : Summable (λ k: ℕ ↦ qσ ^ k) :=
      Zc ej ek
    let Ctrail: ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A: ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B: ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    rcases Real.vgu (1 / r0) with ⟨k0, di⟩
    let A0: ℝ := A * q ^ k0
    let B0: ℝ := B * qσ ^ k0
    have td: Summable (λ k: ℕ ↦ A0 * q ^ k + B0 * qσ ^ k) :=
      (pp.mul_left A0).add (mn.mul_left B0)
    have m4                    :
        Summable λ k: ℕ ↦ ∑' p: S (k + k0), ‖vaa p.1‖⁻¹ ^ τ := by
      refine td.of_nonneg_of_le
        (λ   k ↦  by
          have: ∀ p: S (k + k0), 0 ≤ ‖vaa p.1‖⁻¹ ^ τ := by
            intro p; exact Ql (QH.2 (norm_nonneg _)) _
          exact Zb this)
        (λ   k ↦  by
          let kk: ℕ := k + k0
          let Rk: ℝ := r0 * (2: ℝ) ^ ((kk: ℝ) + 1)
          have fw: (1: ℝ) ≤ Rk:= by
            have tk: k0 ≤ kk + 1:= by
              simp [kk, Nat.add_assoc, Nat.add_comm]
            simpa [Rk] using
              Real.vcN a7 di tk
          have e8    :
              (∑' p: S kk, ‖vaa p.1‖⁻¹ ^ τ) ≤ A * q ^ kk + B * qσ ^ kk:= by
            simpa [S, kfun, Ctrail, A, B, q, qσ] using
              vbg
                (f:= f) (ρ := ρ) (τ := τ) hρ af hf n8 ck a7 a8 kk fw
          have: A * q ^ kk + B * qσ ^ kk = A0 * q ^ k + B0 * qσ ^ k:= by
            simpa [A0, B0, kk] using Real.vfU A B q qσ k k0
          simpa [kk] using (e8.trans_eq this)
        )
    exact (Zg k0).1 m4
  have ep    :=
    (summable_partition (f:= λ p: vab f (Set.univ: Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ τ) b3 (s:= S) hS)
  exact (ep.2 ⟨cc, u7⟩)
theorem vaZ {f: ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf: Differentiable ℂ f) (hnot: ∃ z: ℂ, f z ≠ 0)
    (b7: ∃ C > 0, ∀ z: ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (Nat.floor ρ + 1)):= by
  have hτ : ρ < (Nat.floor ρ + 1: ℝ):= by
    simpa [Nat.cast_add, Nat.cast_one] using (Zl (a:= ρ))
  have hs :=
    vaE (f:= f) (ρ := ρ)
      (τ := (Nat.floor ρ + 1: ℝ)) hρ hτ hf hnot b7
  exact hs.congr λ p ↦ by
    have b5: ((Nat.floor ρ : ℝ) + 1) = ((Nat.floor ρ + 1: ℕ): ℝ):= by
      norm_num
    rw [b5, Real.rpow_natCast]
end Complex.Hadamard
end
end
section
namespace Complex
variable {F: Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem vcE {f: ℂ → F} {r C: ℝ} {z: ℂ}
    (hd: Differentiable ℂ f) (hrpos: 0 < r)
    (hz: z ∈ Metric.ball (0: ℂ) r) (ow: ∀ u: ℂ, ‖u‖ = r → ‖f u‖ ≤ C) :
    ‖f z‖ ≤ C:= by
  let U: Set ℂ := Metric.ball (0: ℂ) r
  have ty:     ∀ u ∈ frontier U, ‖f u‖ ≤ C:= by
    intro u hu
    have hur: ‖u‖ = r:= by
      have pt : frontier (Metric.ball (0: ℂ) r) = Metric.sphere (0: ℂ) r:= by
        simpa using (frontier_ball (x:= (0: ℂ)) (r:= r) (QI hrpos))
      have: u ∈ Metric.sphere (0: ℂ) r:= by simpa [U, pt] using hu
      simpa [X7, dist_zero_right] using this
    exact ow u hur
  exact norm_le_of_forall_mem_frontier_norm_le (f:= f) (U:= U) Metric.isBounded_ball
    hd.diffContOnCl ty (subset_closure hz)
end Complex
end
section
namespace Complex
namespace CartanBound
open Real MeasureTheory intervalIntegral
open scoped Topology ENNReal
private lemma vfN {x: ℝ} (hx: 0 < x) (a23: x ≤ 1) :
    -Real.log x ≤ Real.sqrt (2 / x):= by
  have a2: 0 ≤ x:= Qg hx
  have ht: 0 ≤ -Real.log x:= by
    have: Real.log x ≤ 0:= Real.log_nonpos a2 a23
    linarith
  have o8:                 ∀ {t: ℝ}, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t:= by
    intro t ht
    let g: ℝ → ℝ := λ u ↦ Real.exp u - u ^ 2 / 2
    have ps: ContinuousOn g (Set.Ici (0: ℝ)):= by
      have: Continuous g:= by fun_prop
      simpa using this.continuousOn
    have pr: DifferentiableOn ℝ g (interior (Set.Ici (0: ℝ))):= by
      intro u hu
      have: DifferentiableAt ℝ g u:= by fun_prop
      exact this.differentiableWithinAt
    have fi:         ∀ u ∈ interior (Set.Ici (0: ℝ)), 0 ≤ deriv g u:= by
      intro u hu
      have i2: 0 < u:= by simpa [interior_Ici] using hu
      have j8: deriv g u = Real.exp u - u:= by
        have nl: HasDerivAt Real.exp (Real.exp u) u:= Real.hasDerivAt_exp u
        have en: HasDerivAt (λ z: ℝ ↦ z ^ 2) (2 * u) u:= by
          simpa using! ((hasDerivAt_id u).pow 2)
        have ib: HasDerivAt (λ z: ℝ ↦ z ^ 2 / 2) u u:= by
          simpa using (en.div_const (2: ℝ))
        have hG: HasDerivAt g (Real.exp u - u) u:= by
          simpa [g] using! nl.sub ib
        exact hG.deriv
      have ww: u ≤ Real.exp u:= by
        have h1: u + 1 ≤ Real.exp u:= QN u
        exact (Qc (Qr (by norm_num)) h1)
      have: 0 ≤ Real.exp u - u:= QX.2 ww
      simpa [j8] using this
    have pq: MonotoneOn g (Set.Ici (0: ℝ)) :=
      monotoneOn_of_deriv_nonneg (D:= Set.Ici (0: ℝ)) (hD:= convex_Ici 0)
        ps pr fi
    have r9: g 0 = 1:= by simp [g]
    have a4: g 0 ≤ g t:= pq (by simp) (by simpa [Set.mem_Ici] using ht) ht
    have: (1: ℝ) ≤ Real.exp t - t ^ 2 / 2:= by simpa [g, r9] using a4
    linarith
  have e8: (-Real.log x) ^ 2 / 2 ≤ Real.exp (-Real.log x):= o8 ht
  have t1: Real.exp (-Real.log x) = x⁻¹ := by simp [Real.exp_neg, Zt hx]
  have a27: (-Real.log x) ^ 2 ≤ 2 * Real.exp (-Real.log x):= by nlinarith [e8]
  have a28 : (-Real.log x) ^ 2 ≤ 2 / x:= by simpa [t1, div_eq_mul_inv, mul_assoc] using a27
  have hy: 0 ≤ 2 / x:= QD (by norm_num) (Qg hx)
  exact (Real.le_sqrt ht hy).2 a28
lemma vds {t: ℝ} :
    Real.posLog (1 / |1 - t|) ≤ Real.sqrt (2 / |1 - t|):= by
  by_cases ht: |1 - t| ≤ 1
  · by_cases h0: |1 - t| = 0
    · have: t = 1:= by
        have: 1 - t = 0:= by simpa [abs_eq_zero] using h0
        linarith
      subst this
      simp
    · have a0: 0 < |1 - t| := ZV (Z7 _) (Ne.symm h0)
      have a4: -Real.log |1 - t| ≤ Real.sqrt (2 / |1 - t|) :=
        vfN (x:= |1 - t|) a0 ht
      have b2: Real.log (1 / |1 - t|) = -Real.log |1 - t| := by simp [XK]
      have b3: 0 ≤ Real.log (1 / |1 - t|):= by
        exact Qs ((X2 a0).2 ht)
      have x2: Real.posLog (1 / |1 - t|) = Real.log (1 / |1 - t|) :=
        ZL b3
      calc
        Real.posLog (1 / |1 - t|) = Real.log (1 / |1 - t|):= x2
        _ = -Real.log |1 - t| := b2
        _ ≤ Real.sqrt (2 / |1 - t|):= a4
  · have c0: 1 < |1 - t| := QU ht
    have a51: Real.log (1 / |1 - t|) ≤ 0:= by
      have a0: 0 < |1 - t| := X3 (by norm_num) c0
      have: (1 / |1 - t| : ℝ) ≤ 1:= (Zi a0).2 (Qg c0)
      exact Qc (Qk (by positivity) this) (by simp)
    have x2: Real.posLog (1 / |1 - t|) = 0:= Zy a51
    have a33: 0 ≤ Real.sqrt (2 / |1 - t|):= by
      exact Zw _
    rw [x2]
    exact a33
noncomputable def φ (t: ℝ): ℝ :=
  log⁺ (1 / |1 - t|)
lemma vgh: Measurable φ := by
  unfold φ
  simpa [Real.posLog_def, Real.posLog] using
    (by fun_prop: Measurable λ t: ℝ ↦ max 0 (Real.log (1 / |1 - t|)))
lemma vfp {t: ℝ} (ht: t ≤ (1 / 2: ℝ)): φ t ≤ Real.log 2:= by
  have b3: 0 ≤ (1 - t: ℝ):= by linarith
  have t3: (1 / 2: ℝ) ≤ |1 - t| := by
    have: (1 / 2: ℝ) ≤ (1 - t: ℝ):= by linarith
    simpa [Q5 b3] using this
  have fj: (1 / |1 - t| : ℝ) ≤ 2:= by
    have mm: (0: ℝ) < (1 / 2: ℝ):= by norm_num
    have:= Qy mm t3
    simpa [one_div, div_eq_mul_inv] using this
  have pd: log⁺ (1 / |1 - t|) ≤ log⁺ (2: ℝ) :=
    Real.posLog_le_posLog (by positivity) fj
  have h9: (1: ℝ) ≤ |(2: ℝ)| := by
    simp
  have kt: (log⁺ (2: ℝ)) = Real.log 2:= by
    simpa using (Real.posLog_eq_log h9)
  simpa [φ, kt] using pd
lemma veg {t: ℝ} (ht: (1: ℝ) ≤ |1 - t|): φ t = 0:= by
  have a0: 0 < |1 - t| := Qf (by norm_num) ht
  have fj: (1 / |1 - t| : ℝ) ≤ 1:= (Zi a0).2 ht
  have h9: |(1 / |1 - t| : ℝ)| ≤ 1:= by
    have b3: 0 ≤ (1 / |1 - t| : ℝ):= by positivity
    simpa [Q5 b3] using fj
  have: log⁺ (1 / |1 - t|) = 0:= (Real.posLog_eq_zero_iff _).2 h9
  simpa [φ] using this
lemma viw (t: ℝ): 0 ≤ φ t:= by
  simpa [φ] using (Real.posLog_nonneg (x:= (1 / |1 - t|)))
lemma vhS (t: ℝ): φ t ≤ Real.sqrt (2 / |1 - t|):= by
  simpa [φ, Real.posLog] using
    vds (t:= t)
lemma vbE {A B: ℝ} (oh: A ≤ B) {g: ℝ → ℝ}
    (hg: ∀ t, 0 ≤ g t) (h: ∀ t ∈ Set.Icc A B, φ t ≤ g t) :
    (λ t: ℝ ↦ ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A B))] λ t ↦ ‖g t‖ := by
  refine
    X8 (μ := (volume: MeasureTheory.Measure ℝ))
    (s:= Set.uIoc A B)
      (by simpa using (measurableSet_uIoc: MeasurableSet (Set.uIoc A B))) ?_
  intro t ht
  have ag: t ∈ Set.Ioc A B:= by
    simpa [Set.uIoc_of_le oh] using ht
  have wz: t ∈ Set.Icc A B:= ⟨Qg ag.1, ag.2⟩
  have a4: φ t ≤ g t:= h t wz
  have qz: 0 ≤ φ t:= viw t
  have r9: 0 ≤ g t:= hg t
  simpa [Real.norm_eq_abs, Q5 qz, Q5 r9] using a4
lemma vev {u a: ℂ} {r: ℝ}
    (hur: ‖u‖ = r) (ha: a ≠ 0) (hr: r ≠ ‖a‖) :
    Real.log ‖(1: ℂ) - u / a‖ ≥ -φ (r / ‖a‖):= by
  have q8: 0 < ‖a‖ := Qj.2 ha
  have md: ‖(1: ℂ) - u / a‖ = ‖a - u‖ / ‖a‖ := by
    have: (1: ℂ) - u / a = (a - u) / a:= by
      field_simp [ha]
    calc
      ‖(1: ℂ) - u / a‖ = ‖(a - u) / a‖ := by simp [this]
      _ = ‖a - u‖ / ‖a‖ := by simp
  have a34: |‖a‖ - ‖u‖| ≤ ‖a - u‖ := by
    simpa using (abs_norm_sub_norm_le a u)
  have a3: |‖a‖ - ‖u‖| / ‖a‖ ≤ ‖a - u‖ / ‖a‖ :=
    Qp a34 (Qg q8)
  have h9: |1 - (r / ‖a‖)| = |‖a‖ - ‖u‖| / ‖a‖ := by
    have hu: ‖u‖ = r:= hur
    have f5: (‖a‖ : ℝ) ≠ 0:= q8.ne'
    have h1: (1: ℝ) - (r / ‖a‖) = (‖a‖ - r) / ‖a‖ := by
      field_simp [f5]
    calc
      |1 - (r / ‖a‖)| = |(‖a‖ - r) / ‖a‖| := by simp [h1]
      _ = |‖a‖ - r| / ‖a‖ := by simp [abs_div, Zj q8]
      _ = |‖a‖ - ‖u‖| / ‖a‖ := by simp [hu]
  have mc: |1 - (r / ‖a‖)| ≤ ‖(1: ℂ) - u / a‖ := by
    have: |1 - (r / ‖a‖)| ≤ ‖a - u‖ / ‖a‖ := by
      rw [h9]
      exact a3
    rwa [md]
  have a2:  0 < |1 - (r / ‖a‖)| := by
    have: (1 - (r / ‖a‖): ℝ) ≠ 0:= by
      intro h0
      have: r = ‖a‖ := by
        have: r / ‖a‖ = (1: ℝ):= by linarith
        simpa using (div_eq_iff q8.ne').1 this
      exact hr this
    have: |1 - (r / ‖a‖)| ≠ 0:= by
      simpa [abs_eq_zero] using this
    exact ZV (Z7 _) (Ne.symm this)
  have yd :
      Real.log |1 - (r / ‖a‖)| ≥ -φ (r / ‖a‖):= by
    have:= Real.vgo (x:= |1 - (r / ‖a‖)|)
    simpa [φ, one_div, inv_inv, abs_sub_comm, sub_eq_add_neg] using this
  have ik :
      Real.log |1 - (r / ‖a‖)| ≤ Real.log ‖(1: ℂ) - u / a‖ :=
    Qk (by positivity) mc
  linarith [ik, yd]
noncomputable def K: ℝ :=
  ∫ (t: ℝ) in (1 / 4: ℝ)..(4: ℝ), Real.sqrt (2 / |1 - t|) ∂volume
lemma vhC: 0 ≤ K:= by
  have a4: (1 / 4: ℝ) ≤ (4: ℝ):= by norm_num
  have y7: ∀ t ∈ Set.Icc (1 / 4: ℝ) (4: ℝ), 0 ≤ Real.sqrt (2 / |1 - t|):= by
    intro _t _ht
    exact Zw _
  simpa [K] using (intervalIntegral.integral_nonneg
    (μ := (volume: MeasureTheory.Measure ℝ)) a4 y7)
noncomputable def Cφ : ℝ :=
  Real.log 2 + 4 * K + 1
lemma vij: 0 < Cφ := by
  have b2: 0 < Real.log 2:= by
    simpa using Wn (by norm_num: (1: ℝ) < 2)
  have hK: 0 ≤ K:= vhC
  have: 0 < Real.log 2 + 4 * K:= by nlinarith
  have: 0 < Real.log 2 + 4 * K + 1:= by linarith
  simpa [Cφ] using this
lemma vbd :
    IntervalIntegrable
      (λ t: ℝ ↦ Real.sqrt (2 / |1 - t|))
      volume (1 / 4: ℝ) (4: ℝ):= by
  let f: ℝ → ℝ := λ u ↦ Real.sqrt (2 / |u|)
  have i7:  IntervalIntegrable f volume (0: ℝ) (3: ℝ):= by
    have a6   :
        IntervalIntegrable (λ u: ℝ ↦ u ^ (- (2⁻¹ : ℝ))) volume (0: ℝ) (3: ℝ):= by
      simpa using
        (intervalIntegral.intervalIntegrable_rpow' (a:= (0: ℝ)) (b:= (3: ℝ))
          (r:= (- (2⁻¹ : ℝ))) (by linarith: (-1: ℝ) < - (2⁻¹ : ℝ)))
    have en :
        IntervalIntegrable (λ u: ℝ ↦ Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) volume (0: ℝ) (3: ℝ) :=
      a6.const_mul (Real.sqrt 2)
    have b8  :
        Set.EqOn f (λ u: ℝ ↦ Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) (Set.uIoc (0: ℝ) (3: ℝ)):= by
      intro u hu
      have f2 : u ∈ Set.Ioc (0: ℝ) (3: ℝ):= by
        simpa [Set.uIoc_of_le (show (0: ℝ) ≤ 3 by norm_num)] using hu
      have i2: 0 < u:= f2.1
      have ry : 0 ≤ u:= Qg i2
      have h9: |u| = u:= Q5 ry
      have: f u = Real.sqrt (2 / u):= by simp [f, h9]
      calc
        f u = Real.sqrt (2 / u):= this
        _ = Real.sqrt 2 / Real.sqrt u:= by simp
        _ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by simp [div_eq_mul_inv]
        _ = Real.sqrt 2 * (u ^ (2⁻¹ : ℝ))⁻¹ := by simp [Real.sqrt_eq_rpow]
        _ = Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ)):= by
              have h: (u ^ (2⁻¹ : ℝ))⁻¹ = u ^ (- (2⁻¹ : ℝ)):= by
                simpa using (Z0 ry (2⁻¹ : ℝ)).symm
              simp [h]
    exact
      (IntervalIntegrable.congr (a:= (0: ℝ)) (b:= (3: ℝ))
          (μ := (volume: MeasureTheory.Measure ℝ))
          (f:= λ u: ℝ ↦ Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) (g:= f) b8.symm)
        en
  have a64  : IntervalIntegrable f volume (0: ℝ) (3 / 4: ℝ) :=
    i7.mono_set  (by
      intro u hu
      have d2: Set.uIcc (0: ℝ) (3 / 4: ℝ) ⊆ Set.uIcc (0: ℝ) (3: ℝ):= by
        refine Set.uIcc_subset_uIcc ?_ ?_
        · simp
        · have h0: (0: ℝ) ≤ (3 / 4: ℝ):= by nlinarith
          have h1: (3 / 4: ℝ) ≤ (3: ℝ):= by nlinarith
          exact (Set.mem_uIcc).2 (Or.inl ⟨h0, h1⟩)
      exact d2 hu)
  have ff    :
      IntervalIntegrable (λ t: ℝ ↦ Real.sqrt (2 / |1 - t|)) volume (1 / 4: ℝ) (1: ℝ):= by
    have kc :
        IntervalIntegrable (λ t: ℝ ↦ f (1 - t)) volume (1: ℝ) ((1: ℝ) - (3 / 4: ℝ)):= by
      simpa using (a64.comp_sub_left (c:= (1: ℝ)))
    have dz :
        IntervalIntegrable (λ t: ℝ ↦ f (1 - t)) volume ((1: ℝ) - (3 / 4: ℝ)) (1: ℝ) :=
      kc.symm
    have d2: ((1: ℝ) - (3 / 4: ℝ)) = (1 / 4: ℝ):= by norm_num
    have sc : IntervalIntegrable (λ t: ℝ ↦ f (1 - t)) volume (1 / 4: ℝ) (1: ℝ):= by
      simpa [d2] using dz
    simpa [f] using sc
  have aw     :
      IntervalIntegrable (λ t: ℝ ↦ Real.sqrt (2 / |1 - t|)) volume (1: ℝ) (4: ℝ):= by
    have kc :
        IntervalIntegrable (λ t: ℝ ↦ f (t - 1)) volume (1: ℝ) ((3: ℝ) + (1: ℝ)):= by
      simpa using (i7.comp_sub_right (c:= (1: ℝ)))
    have d2: ((3: ℝ) + (1: ℝ)) = (4: ℝ):= by norm_num
    have dz : IntervalIntegrable (λ t: ℝ ↦ f (t - 1)) volume (1: ℝ) (4: ℝ):= by
      simpa [d2] using kc
    have p4     :
        Set.EqOn (λ t: ℝ ↦ f (t - 1)) (λ t: ℝ ↦ Real.sqrt (2 / |1 - t|))
          (Set.uIoc (1: ℝ) (4: ℝ)):= by
      intro t _ht
      simp [f, abs_sub_comm]
    exact
      (IntervalIntegrable.congr (a:= (1: ℝ)) (b:= (4: ℝ))
          (μ := (volume: MeasureTheory.Measure ℝ))
          (f:= λ t: ℝ ↦ f (t - 1)) (g:= λ t: ℝ ↦ Real.sqrt (2 / |1 - t|)) p4)
        dz
  exact ff.trans aw
lemma vby {A t: ℝ} (hA: A ≤ (1 / 4: ℝ))
    (ht: t ∈ Set.Icc A (2 * A)) :
    φ t ≤ Real.log 2:= by
  have wy: t ≤ (1 / 2: ℝ):= by
    exact ht.2.trans (by nlinarith [hA])
  exact vfp wy
lemma vet {t: ℝ} (ht: (2: ℝ) ≤ t): φ t = 0:= by
  have t3: (1: ℝ) ≤ |1 - t| := by
    have: (1: ℝ) ≤ t - 1:= by linarith
    have: (1: ℝ) ≤ |t - 1| := by
      simpa [Q5 (by linarith: 0 ≤ t - 1)] using this
    simpa [abs_sub_comm] using this
  exact veg t3
lemma vbR {A: ℝ} (q6: 0 ≤ A)
    (hA: A ≤ (1 / 4: ℝ)) :
    IntervalIntegrable φ volume A (2 * A):= by
  have f0: A ≤ 2 * A:= by nlinarith
  have c3: IntervalIntegrable (λ _: ℝ ↦ (Real.log 2: ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  have fa :
      AEStronglyMeasurable (λ t: ℝ ↦ φ t) (volume.restrict (Set.uIoc A (2 * A))) :=
    (vgh.aestronglyMeasurable: _)
  have t2   :
      (λ   t: ℝ ↦  ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A (2 * A)))]
        λ _ ↦ ‖(Real.log 2: ℝ)‖ := by
    refine vbE (A:= A) (B:= 2 * A) f0
      (g:= λ _ ↦ (Real.log 2: ℝ)) (hg:= λ _ ↦ ?_) ?_
    · simpa using (Qs (by norm_num: (1: ℝ) ≤ 2))
    · intro t ht
      exact vby hA ht
  exact Xz c3 fa t2
lemma vdR {A: ℝ} (hA: (2: ℝ) ≤ A) :
    IntervalIntegrable φ volume A (2 * A):= by
  have f0: A ≤ 2 * A:= by nlinarith
  have b8: Set.EqOn (λ t: ℝ ↦ φ t) (λ _ ↦ (0: ℝ)) (Set.uIoc A (2 * A)):= by
    intro t ht
    have ag: t ∈ Set.Ioc A (2 * A):= by
      simpa [Set.uIoc_of_le f0] using ht
    exact vet (Qc hA (Qg ag.1))
  have hz: IntervalIntegrable (λ _: ℝ ↦ (0: ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  exact (IntervalIntegrable.congr (a:= A) (b:= (2 * A))
    (μ := (volume: MeasureTheory.Measure ℝ))
    (f:= λ _ ↦ (0: ℝ)) (g:= λ t ↦ φ t) (by
      intro t ht
      simpa using (b8 (x:= t) ht).symm)) hz
lemma vaQ {A: ℝ}
    (a9: (1 / 4: ℝ) ≤ A) (c6: A ≤ (2: ℝ)) :
    IntervalIntegrable (λ t: ℝ ↦ Real.sqrt (2 / |1 - t|)) volume A (2 * A):= by
  have o7        :
      IntervalIntegrable (λ t: ℝ ↦ Real.sqrt (2 / |1 - t|))
        (volume: MeasureTheory.Measure ℝ) (1 / 4: ℝ) (4: ℝ) :=
    vbd
  refine o7.mono_set ?_
  refine Set.uIcc_subset_uIcc ?_ ?_
  · exact (Set.mem_uIcc).2 (Or.inl ⟨a9, by nlinarith [c6]⟩)
  · exact (Set.mem_uIcc).2 (Or.inl ⟨by nlinarith [a9], by nlinarith [c6]⟩)
lemma vbI {A: ℝ}
    (a9: (1 / 4: ℝ) ≤ A) (c6: A ≤ (2: ℝ)) :
    IntervalIntegrable φ volume A (2 * A):= by
  have f0: A ≤ 2 * A:= by nlinarith [a9]
  have ec :
      IntervalIntegrable (λ t: ℝ ↦ Real.sqrt (2 / |1 - t|)) volume A (2 * A) :=
    vaQ a9 c6
  have fa :
      AEStronglyMeasurable (λ t: ℝ ↦ φ t) (volume.restrict (Set.uIoc A (2 * A))) :=
    (vgh.aestronglyMeasurable: _)
  have t2   :
      (λ   t: ℝ ↦  ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A (2 * A)))]
        λ t ↦ ‖Real.sqrt (2 / |1 - t|)‖ := by
    refine vbE (A:= A) (B:= 2 * A) f0
      (g:= λ t ↦ Real.sqrt (2 / |1 - t|)) (hg:= λ _ ↦ Zw _) ?_
    intro t _ht
    exact vhS t
  exact Xz ec fa t2
lemma veI {A: ℝ} (hA: 0 ≤ A) :
    IntervalIntegrable φ volume A (2 * A):= by
  by_cases q6: A = 0
  · subst q6
    simp
  cases Zo A (1 / 4: ℝ) with
  | inl j4 =>
      exact vbR hA j4
  | inr m1          =>
      cases Zo (2: ℝ) A with
      | inl mz =>
          exact vdR mz
      | inr q5 =>
          exact vbI m1 q5
lemma vdl {a R: ℝ} (ha: 0 < a) (hR: 0 ≤ R) :
    IntervalIntegrable (λ r: ℝ ↦ φ (r / a)) volume R (2 * R):= by
  have f5: a ≠ 0:= QI ha
  have fx: 0 ≤ R / a:= by
    exact QD hR (Qg ha)
  have hφ : IntervalIntegrable φ volume (R / a) (2 * (R / a)) :=
    veI (A:= (R / a)) fx
  have:= (hφ.comp_mul_right (c:= (a⁻¹ : ℝ)))
  have rv: a * (R * (a⁻¹ * 2)) = (2 * R):= by
    field_simp [f5]
  simpa [div_eq_mul_inv, f5, rv, mul_assoc, mul_left_comm, mul_comm] using this
lemma vin: Real.log 2 ≤ Cφ := by
  dsimp [Cφ]
  have hK: 0 ≤ K:= vhC
  linarith [hK]
lemma vfq: (4 * K + 1: ℝ) ≤ Cφ := by
  dsimp [Cφ]
  have m0: 0 ≤ Real.log 2:= Qs (by norm_num)
  linarith [m0]
lemma veF {A: ℝ} (q6: 0 ≤ A) (hA: A ≤ (1 / 4: ℝ)) :
    (∫ (t: ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A:= by
  have f0: A ≤ 2 * A:= by nlinarith
  have ak: IntervalIntegrable φ volume A (2 * A) :=
    vbR q6 hA
  have c3: IntervalIntegrable (λ _: ℝ ↦ (Real.log 2: ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  have x4      :
      (∫ (t: ℝ) in A..(2 * A), φ t ∂volume)
        ≤ ∫ (t: ℝ) in A..(2 * A), (Real.log 2: ℝ) ∂volume:= by
    refine intervalIntegral.integral_mono_on (μ := (volume: MeasureTheory.Measure ℝ))
      f0 ak c3 ?_
    intro t ht
    exact vby hA ht
  have ng :
      (∫ (t: ℝ) in A..(2 * A), (Real.log 2: ℝ) ∂volume) = A * Real.log 2:= by
    simp [QY, sub_eq_add_neg, add_assoc, two_mul]
  have v5: A * Real.log 2 ≤ Cφ * A:= by
    have:= Qa vin q6
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  exact Qc (by simpa [ng] using x4) v5
lemma veE {A: ℝ} (hA: (2: ℝ) ≤ A) :
    (∫ (t: ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A:= by
  have f0: A ≤ 2 * A:= by nlinarith
  have qz: Set.EqOn (λ t: ℝ ↦ φ t) (λ _ ↦ (0: ℝ)) (Set.uIcc A (2 * A)):= by
    intro t ht
    have sg : t ∈ Set.Icc A (2 * A):= by
      simpa [Set.uIcc_of_le f0] using ht
    exact vet (Qc hA sg.1)
  have j0: (∫ (t: ℝ) in A..(2 * A), φ t ∂volume) = 0:= by
    simpa using intervalIntegral.integral_congr (μ := (volume: MeasureTheory.Measure ℝ)) qz
  have b3: (0: ℝ) ≤ Cφ * A:= Qm (Qg vij) (by linarith)
  simpa [j0] using b3
lemma vbT {A: ℝ}
    (a9: (1 / 4: ℝ) ≤ A) (c6: A ≤ (2: ℝ)) :
    (∫ (t: ℝ) in A..(2 * A), Real.sqrt (2 / |1 - t|) ∂volume) ≤ K:= by
  let s (t: ℝ): ℝ := Real.sqrt (2 / |1 - t|)
  have f0: A ≤ 2 * A:= by nlinarith [a9]
  have jo : (2 * A: ℝ) ≤ 4:= by nlinarith [c6]
  have o7: IntervalIntegrable s volume (1 / 4: ℝ) (4: ℝ):= by
    simpa [s] using vbd
  have yi    :
      (∫ (t: ℝ) in A..(2 * A), s t ∂volume)
        ≤ ∫ (t: ℝ) in (1 / 4: ℝ)..(4: ℝ), s t ∂volume:= by
    refine intervalIntegral.integral_mono_interval (μ := (volume: MeasureTheory.Measure ℝ))
      (c:= (1 / 4: ℝ)) (d:= (4: ℝ)) (a:= A) (b:= (2 * A))
      a9 f0 jo ?_ o7
    exact Qe (λ _t ↦ Zw _)
  simpa [K, s] using yi
lemma vcS {A: ℝ} (hA: (1 / 4: ℝ) ≤ A) :
    K ≤ (4 * K + 1) * A:= by
  have v5: 1 ≤ 4 * A:= by nlinarith [hA]
  have hK: 0 ≤ K:= vhC
  nlinarith [hK, v5]
lemma veD {A: ℝ}
    (a9: (1 / 4: ℝ) ≤ A) (c6: A ≤ (2: ℝ)) :
    (∫ (t: ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A:= by
  let s (t: ℝ): ℝ := Real.sqrt (2 / |1 - t|)
  have f0: A ≤ 2 * A:= by nlinarith [a9]
  have ak: IntervalIntegrable φ volume A (2 * A) :=
    vbI a9 c6
  have ec: IntervalIntegrable s volume A (2 * A):= by
    simpa [s] using
      vaQ a9 c6
  have x4      :
      (∫ (t: ℝ) in A..(2 * A), φ t ∂volume)
        ≤ ∫ (t: ℝ) in A..(2 * A), s t ∂volume:= by
    refine intervalIntegral.integral_mono_on
      (μ := (volume: MeasureTheory.Measure ℝ)) f0 ak ec ?_
    intro t _ht
    exact vhS t
  have kh: (∫ (t: ℝ) in A..(2 * A), s t ∂volume) ≤ (4 * K + 1) * A:= by
    have hK: (∫ (t: ℝ) in A..(2 * A), s t ∂volume) ≤ K:= by
      simpa [s] using vbT a9 c6
    exact Qc hK (vcS a9)
  have v5: (4 * K + 1: ℝ) * A ≤ Cφ * A :=
    Qb vfq (by nlinarith [a9])
  exact Qc x4 (Qc kh v5)
lemma vfP {A: ℝ} (hA: 0 ≤ A) :
    (∫ (t: ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A:= by
  by_cases q6: A = 0
  · subst q6
    simp [Cφ, φ, K]
  cases Zo A (1 / 4: ℝ) with
  | inl j4 =>
      exact veF hA j4
  | inr m1          =>
      cases Zo (2: ℝ) A with
      | inl mz =>
          exact veE mz
      | inr q5 =>
          exact veD m1 q5
open scoped BigOperators
lemma vff {R: ℝ} (hR: 0 < R) :
    (volume: MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R)) ≠ 0:= by
  have a0: (0: ℝ) < 2 * R - R:= by nlinarith [hR]
  simp [Real.volume_Ioc, ENNReal.ofReal_eq_zero, not_le_of_gt a0]
lemma vdr (bad: Finset ℝ) {R: ℝ} (hR: 0 < R) :
    (volume: MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R) \ (bad: Set ℝ)) ≠ 0:= by
  have jh: (volume: MeasureTheory.Measure ℝ) (bad: Set ℝ) = 0:= by
    simpa using (bad.measure_zero (μ := (volume: MeasureTheory.Measure ℝ)))
  have d6    :
      (volume: MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R) \ (bad: Set ℝ))
        = (volume: MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R)):= by
    simpa [Set.sdiff_eq, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
      (MeasureTheory.measure_sdiff_null (s:= Set.Ioc R (2 * R)) (t:= (bad: Set ℝ))
        jh)
  simpa [d6] using vff hR
lemma vcp (bad: Finset ℝ) {R: ℝ} (hR: 0 < R) :
    (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad: Set ℝ)) ≠ 0:= by
  have ou: Set.Ioc R (2 * R) \ (bad: Set ℝ) ⊆ Set.Ioc R (2 * R):= by
    intro r hr
    exact hr.1
  have tp     :
      (Set.Ioc R (2 * R) \ (bad: Set ℝ)) ∩ Set.Ioc R (2 * R)
        = (Set.Ioc R (2 * R) \ (bad: Set ℝ)):= by
    exact Set.inter_eq_left.mpr ou
  simpa [MeasureTheory.Measure.restrict_apply, measurableSet_Ioc, tp] using
    vdr bad hR
lemma vfb {a R: ℝ} (ha: 0 < a) (hR: 0 ≤ R) :
    (∫ (r: ℝ) in R..(2 * R), φ (r / a) ∂volume) ≤ Cφ * R:= by
  have f5: a ≠ 0:= QI ha
  have kj   :
      (∫ (r: ℝ) in R..(2 * R), φ (r / a) ∂volume)
        = a * (∫ (t: ℝ) in (R / a)..(2 * R / a), φ t ∂volume):= by
    simp [smul_eq_mul, mul_left_comm, mul_comm, div_eq_mul_inv, f5]
  rw [kj]
  have hA: 0 ≤ R / a:= by
    exact QD hR ha.le
  have a4: (∫ (t: ℝ) in (R / a)..(2 * (R / a)), φ t ∂volume) ≤ Cφ * (R / a) :=
    vfP (A:= R / a) hA
  have b8: (2 * R / a) = 2 * (R / a):= by ring
  have a52 :
      (∫ (t: ℝ) in (R / a)..(2 * R / a), φ t ∂volume) ≤ Cφ * (R / a):= by
    simpa [b8] using a4
  have p9: 0 ≤ a:= ha.le
  have:= Qa a52 p9
  have ng: a * (Cφ * (R / a)) = Cφ * R:= by
    field_simp [f5]
  simpa [ng, mul_assoc, mul_left_comm, mul_comm] using this
lemma vea
    {ι : Type} (s: Finset ι) (w: ι → ℝ) (a: ι → ℝ)
    (ha: ∀ i ∈ s, 0 < a i) {R: ℝ} (hR: 0 ≤ R) :
    IntervalIntegrable (∑ i ∈ s, λ r: ℝ ↦ w i * φ (r / a i))
      volume R (2 * R):= by
  refine IntervalIntegrable.sum (μ := volume) (a:= R) (b:= 2 * R)
    (s:= s) (f:= λ i: ι ↦ λ r: ℝ ↦ w i * φ (r / a i)) ?_
  intro i hi
  have qv: IntervalIntegrable (λ r: ℝ ↦ φ (r / a i)) volume R (2 * R) :=
    vdl (a:= a i) (R:= R) (ha i hi) hR
  simpa [mul_assoc] using qv.const_mul (w i)
lemma vdm
    {ι : Type} (s: Finset ι) (w: ι → ℝ) (a: ι → ℝ)
    (hw: ∀ i ∈ s, 0 ≤ w i) (ha: ∀ i ∈ s, 0 < a i) {R: ℝ} (hR: 0 ≤ R) :
    (∫ r in R..(2 * R), (∑ i ∈ s, λ r: ℝ ↦ w i * φ (r / a i)) r ∂volume)
      ≤ Cφ * (∑ i ∈ s, w i) * R:= by
  have hint: ∀ i ∈ s, IntervalIntegrable (λ r: ℝ ↦ w i * φ (r / a i))
      volume R (2 * R):= by
    intro i hi
    have qv: IntervalIntegrable (λ r: ℝ ↦ φ (r / a i)) volume R (2 * R) :=
      vdl (a:= a i) (R:= R) (ha i hi) hR
    simpa [mul_assoc] using qv.const_mul (w i)
  have kg       :
      (∫ r in R..(2 * R), (∑ i ∈ s, λ r: ℝ ↦ w i * φ (r / a i)) r ∂volume)
        = ∑ i ∈ s, ∫ r in R..(2 * R), (λ r: ℝ ↦ w i * φ (r / a i)) r
            ∂volume:= by
    simpa using
      (intervalIntegral.integral_finsetSum (μ := volume) (a:= R) (b:= 2 * R)
        (s:= s) (f:= λ i: ι ↦ λ r: ℝ ↦ w i * φ (r / a i)) hint)
  rw [kg]
  have c8      :
      (∑ i ∈ s, ∫ r in R..(2 * R), (λ r: ℝ ↦ w i * φ (r / a i)) r ∂volume)
        ≤ ∑ i ∈ s, w i * (Cφ * R):= by
    refine Qt ?_
    intro i hi
    have a41 :
        (∫ r in R..(2 * R), φ (r / a i) ∂volume) ≤ Cφ * R :=
      vfb (a:= a i) (R:= R) (ha i hi) hR
    have:= Qa a41 (hw i hi)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  refine Qc c8 ?_
  have: (∑ i ∈ s, w i * (Cφ * R)) = Cφ * (∑ i ∈ s, w i) * R:= by
    calc
      (∑ i ∈ s, w i * (Cφ * R)) = (∑ i ∈ s, w i) * (Cφ * R):= by
        simp [Wd]
      _ = Cφ * (∑ i ∈ s, w i) * R:= by
        ac_rfl
  exact QA this
lemma vbL
    {ι : Type} (s: Finset ι) (w: ι → ℝ) (a: ι → ℝ)
    (hw: ∀ i ∈ s, 0 ≤ w i) (ha: ∀ i ∈ s, 0 < a i)
    (bad: Finset ℝ) {R: ℝ} (hR: 0 < R) :
    ∃ r ∈ Set.Ioc R (2 * R), r ∉ bad ∧
      (∑ i ∈ s, w i * φ (r / a i)) ≤ Cφ * (∑ i ∈ s, w i):= by
  by_contra a72
  have dk      :
      ∀ r ∈ Set.Ioc R (2 * R), r ∉ bad →
        Cφ * (∑ i ∈ s, w i) < (∑ i ∈ s, w i * φ (r / a i)):= by
    intro r hr eh
    have: ¬(∑ i ∈ s, w i * φ (r / a i)) ≤ Cφ * (∑ i ∈ s, w i):= by
      intro a4
      exact a72 ⟨r, hr, eh, a4⟩
    exact QU this
  let g: ℝ → ℝ := ∑ i ∈ s, λ r: ℝ ↦ w i * φ (r / a i)
  have tv: IntervalIntegrable g volume R (2 * R):= by
    simpa [g] using vea s w a ha hR.le
  have fr :
      IntervalIntegrable (λ _r: ℝ ↦ Cφ * (∑ i ∈ s, w i)) volume R (2 * R) :=
    intervalIntegrable_const
  have mg       :
      (volume.restrict (Set.Ioc R (2 * R)))
        {r | Cφ * (∑ i ∈ s, w i) < g r} ≠ 0:= by
    have a74: Set.Ioc R (2 * R) \ (bad: Set ℝ) ⊆ {r | Cφ * (∑ i ∈ s, w i) < g r} := by
      intro r hr
      have ei: r ∈ Set.Ioc R (2 * R):= hr.1
      have eh: r ∉ bad:= by simpa using hr.2
      simpa [g] using dk r ei eh
    have a4  :
        (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad: Set ℝ))
          ≤ (volume.restrict (Set.Ioc R (2 * R))) {r | Cφ * (∑ i ∈ s, w i) < g r} :=
      MeasureTheory.measure_mono a74
    have xo :
        (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad: Set ℝ)) ≠ 0:= by
      exact vcp bad hR
    intro j0
    have: (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad: Set ℝ)) = 0 :=
      le_antisymm (Qc a4 (QA j0)) (by positivity)
    exact xo this
  have pk      :
      (∫ r in R..(2 * R), (Cφ * (∑ i ∈ s, w i)) ∂volume)
        < ∫ r in R..(2 * R), g r ∂volume:= by
    have o0: R ≤ 2 * R:= by nlinarith [hR.le]
    refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero (μ := volume)
      (a:= R) (b:= 2 * R) (f:= λ _ ↦ (Cφ * (∑ i ∈ s, w i))) (g:= g)
      o0 fr tv ?_ mg
    have s5: ∀ᵐ r ∂ (volume.restrict (Set.Ioc R (2 * R))), r ∈ Set.Ioc R (2 * R) :=
      MeasureTheory.ae_restrict_mem (by simp)
    have pf :
        ∀ᵐ r ∂ (volume.restrict (Set.Ioc R (2 * R))), r ∉ (bad: Set ℝ):= by
      simpa using
        (bad.finite_toSet.countable.ae_notMem (μ := (volume.restrict (Set.Ioc R (2 * R)))))
    filter_upwards [s5, pf] with r ei kn
    have gw : r ∉ bad:= by simpa using kn
    exact Qg (by simpa [g] using dk r ei gw)
  have cy :
      (∫ r in R..(2 * R), (Cφ * (∑ i ∈ s, w i)) ∂volume) = Cφ * (∑ i ∈ s, w i) * R:= by
    simp [QY, sub_eq_add_neg, mul_comm]
    ring
  have yq :
      (∫ r in R..(2 * R), g r ∂volume) ≤ Cφ * (∑ i ∈ s, w i) * R:= by
    simpa [g] using vdm s w a hw ha hR.le
  have: ¬(Cφ * (∑ i ∈ s, w i) * R < Cφ * (∑ i ∈ s, w i) * R):= Wr _
  have py: Cφ * (∑ i ∈ s, w i) * R < Cφ * (∑ i ∈ s, w i) * R:= by
    have:= pk
    simpa [cy] using (this.trans_le yq)
  exact this py
end CartanBound
end Complex
end
section
noncomputable section
namespace Complex.Hadamard
open Complex Real
lemma vdO
    {m: ℕ} {τ r: ℝ} {u a: ℂ}
    (hur: ‖u‖ = r)
    (ig : (m: ℝ) ≤ τ) :
    max 1 (‖u / a‖ ^ m) ≤ 1 + (r / ‖a‖) ^ τ := by
  by_cases hx: ‖u / a‖ ≤ 1
  · have ia: ‖u / a‖ ^ m ≤ 1:= pow_le_one₀ (norm_nonneg (u / a)) hx
    have a8: 0 ≤ r:= by simpa [hur] using (norm_nonneg u)
    have e9: 0 ≤ r / ‖a‖ := QD a8 (norm_nonneg a)
    have b3: 0 ≤ (r / ‖a‖) ^ τ := Ql e9 τ
    have th: (1: ℝ) ≤ 1 + (r / ‖a‖) ^ τ := Qr b3
    have mi: ‖u / a‖ ^ m ≤ 1 + (r / ‖a‖) ^ τ := ia.trans th
    exact (max_le_iff).2 ⟨th, mi⟩
  · have g0: 1 < ‖u / a‖ := QU hx
    have a6 :
        (‖u / a‖ : ℝ) ^ (m: ℝ) ≤ (‖u / a‖ : ℝ) ^ τ :=
      Za (Qg g0) ig
    have xk : ‖u / a‖ ^ m ≤ (‖u / a‖ : ℝ) ^ τ := by
      simpa [Real.rpow_natCast] using a6
    have mf: max 1 (‖u / a‖ ^ m) ≤ 1 + ‖u / a‖ ^ m:= by
      refine max_le (Qr (by positivity)) (QR (by positivity))
    have: max 1 (‖u / a‖ ^ m) ≤ 1 + (‖u / a‖ : ℝ) ^ τ :=
      mf.trans (by nlinarith [xk])
    simpa [norm_div, hur] using this
lemma vdt
    {m: ℕ} {τ r: ℝ} {u a: ℂ}
    (hur: ‖u‖ = r) (ha: a ≠ 0) (hr: r ≠ ‖a‖)
    (ig : (m: ℝ) ≤ τ) :
    ‖(vae m (u / a))⁻¹‖
      ≤ Real.exp (CartanBound.φ (r / ‖a‖) + (m: ℝ) * (1 + (r / ‖a‖) ^ τ)):= by
  have mh :
      Real.log ‖(1: ℂ) - u / a‖ ≥ -CartanBound.φ (r / ‖a‖) :=
    CartanBound.vev (hur:= hur) (ha:= ha) (hr:= hr)
  have e9 :=
    vcc (m:= m) (z:= (u / a))
  have fe    :
      Real.log ‖vae m (u / a)‖
        ≥ -CartanBound.φ (r / ‖a‖) - (m: ℝ) * max 1 (‖u / a‖ ^ m):= by
    have ku :=
      vcw m (u / a)
    linarith [e9, mh, ku]
  have x2 :
      max 1 (‖u / a‖ ^ m) ≤ 1 + (r / ‖a‖) ^ τ :=
    vdO (m:= m) (τ := τ) (r:= r) (u:= u) (a:= a) hur ig
  have x1      :
      -Real.log ‖vae m (u / a)‖
        ≤ CartanBound.φ (r / ‖a‖) + (m: ℝ) * (1 + (r / ‖a‖) ^ τ):= by
    have: -Real.log ‖vae m (u / a)‖
        ≤ CartanBound.φ (r / ‖a‖) + (m: ℝ) * max 1 (‖u / a‖ ^ m):= by
      linarith [fe]
    have g1: 0 ≤ (m: ℝ):= by exact_mod_cast (Zk m)
    exact this.trans (by nlinarith [Qa x2 g1])
  have a0: 0 < ‖vae m (u / a)‖ := by
    have: vae m (u / a) ≠ 0:= by
      intro h0
      have: u / a = (1: ℂ):= (vbb m (u / a)).1 h0
      have: u = a:= (Zr ha).1 this
      have: r = ‖a‖ := by simpa [this] using hur.symm
      exact (hr this).elim
    exact Qj.2 this
  have b8  :
      ‖(vae m (u / a))⁻¹‖ =
        Real.exp (-Real.log ‖vae m (u / a)‖):= by
    simp [norm_inv, Real.exp_neg, Zt a0]
  have:= Qq.2 x1
  simpa [b8] using this
lemma vdC
    {m: ℕ} {τ r: ℝ} {u a: ℂ}
    (hur: ‖u‖ = r) (ha: a ≠ 0)
    (hz: ‖u / a‖ ≤ (1 / 2: ℝ)) (dv: τ ≤ (m + 1: ℝ)) :
    ‖(vae m (u / a))⁻¹‖ ≤ Real.exp ((2: ℝ) * (r / ‖a‖) ^ τ):= by
  by_cases hu: u = 0
  · subst hu
    have a8: r = 0:= by simpa [hur] using (norm_zero: ‖(0: ℂ)‖ = 0)
    subst a8
    have h0: 0 ≤ ((0: ℝ) / ‖a‖) ^ τ := by
      exact Ql (by positivity: (0: ℝ) ≤ 0 / ‖a‖) τ
    have h0' : 0 ≤ (2: ℝ) * ((0: ℝ) / ‖a‖) ^ τ := Qm (by norm_num) h0
    have t1: (1: ℝ) ≤ Real.exp ((2: ℝ) * ((0: ℝ) / ‖a‖) ^ τ) :=
      (Real.one_le_exp_iff).2 h0'
    simpa using t1
  have fe :=
    vcT (m:= m) (z:= (u / a)) hz
  have x1: -Real.log ‖vae m (u / a)‖ ≤ (2: ℝ) * (r / ‖a‖) ^ τ := by
    have h1: -Real.log ‖vae m (u / a)‖ ≤ (2: ℝ) * ‖u / a‖ ^ (m + 1):= by
      linarith [fe]
    set x: ℝ := ‖u / a‖
    have g0: x ≤ 1:= Qc (by simpa [x] using hz) (by norm_num)
    have wr: 0 < x:= by
      simpa [x] using (Qj.2 (XU hu ha))
    have ra : τ ≤ ((m + 1: ℕ): ℝ):= by
      simpa [Nat.cast_add, Nat.cast_one] using dv
    have o9: x ^ ((m + 1: ℕ): ℝ) ≤ x ^ τ :=
      Real.rpow_le_rpow_of_exponent_ge wr g0 ra
    have a6: x ^ (m + 1) ≤ x ^ τ := by
      simpa [← Real.rpow_natCast] using o9
    have h2x: (2: ℝ) * x ^ (m + 1) ≤ (2: ℝ) * x ^ τ :=
      Qa a6 (by positivity)
    have h2: (2: ℝ) * ‖u / a‖ ^ (m + 1) ≤ (2: ℝ) * (‖u / a‖ : ℝ) ^ τ := by
      simpa [x] using h2x
    have h3: (‖u‖ / ‖a‖) ^ τ = (r / ‖a‖) ^ τ := by
      simp [hur]
    exact (h1.trans h2).trans_eq (by simp [h3])
  have a0: 0 < ‖vae m (u / a)‖ := by
    have: vae m (u / a) ≠ 0:= by
      intro h0
      have: u / a = (1: ℂ):= (vbb m (u / a)).1 h0
      have: u = a:= (Zr ha).1 this
      have: (‖u / a‖ : ℝ) = 1:= by simpa [this] using (by simp [ha])
      linarith [hz, this]
    exact Qj.2 this
  have b8  :
      ‖(vae m (u / a))⁻¹‖ =
        Real.exp (-Real.log ‖vae m (u / a)‖):= by
    simp [norm_inv, Real.exp_neg, Zt a0]
  have:= Qq.2 x1
  simpa [b8] using this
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
private lemma vaL [DecidableEq α] (s: Finset α) (u: α → ℝ) :
    Summable (λ a ↦ if a ∈ s then u a else 0) :=
  summable_of_ne_finset_zero (s:= s) λ a ha ↦ by simp [ha]
private lemma vdv [DecidableEq α] (s: Finset α) (u: α → ℝ) :
    (∑' a, if a ∈ s then u a else 0) = ∑ a ∈ s, u a:= by
  classical
  simpa [Finset.sum_ite] using
    (hasSum_sum_of_ne_finset_zero (s:= s) (f:= λ a ↦ if a ∈ s then u a else 0)
      λ a ha ↦ by simp [ha]).tsum_eq
private lemma viE (u₁ u₂ u₃ u₄ : α → ℝ)
    (h₁ : Summable u₁) (h₂ : Summable u₂) (h₃ : Summable u₃) (h₄ : Summable u₄) :
    tsum (λ a ↦ ((u₁ a + u₂ a) + u₃ a) + u₄ a)
      = tsum u₁ + tsum u₂ + tsum u₃ + tsum u₄ := by
  calc
    tsum (λ a ↦ ((u₁ a + u₂ a) + u₃ a) + u₄ a)
        = tsum (λ a ↦ (u₁ a + u₂ a) + (u₃ a + u₄ a)):= by
          simp [add_comm, add_left_comm]
    _ = tsum (λ a ↦ u₁ a + u₂ a) + tsum (λ a ↦ u₃ a + u₄ a) :=
        Xk (h₁.add h₂) (h₃.add h₄)
    _ = tsum u₁ + tsum u₂ + tsum u₃ + tsum u₄ := by
        rw [Xk h₁ h₂, Xk h₃ h₄]
        ring
end CartanFiniteSum
noncomputable def vaS (m: ℕ) (τ Sτ : ℝ): ℝ :=
  ((CartanBound.Cφ + (2: ℝ) * m) * (4: ℝ) ^ τ + 3) * (Sτ + 1)
lemma veP {m: ℕ} {τ Sτ : ℝ} (hSτ : 0 ≤ Sτ) :
    0 ≤ vaS m τ Sτ := by
  have hS: 0 ≤ Sτ + 1:= by linarith
  have hA: 0 ≤ (CartanBound.Cφ + (2: ℝ) * m) * (4: ℝ) ^ τ + 3:= by
    have vz : 0 ≤ CartanBound.Cφ := Qg CartanBound.vij
    have g1: 0 ≤ (m: ℝ):= by exact_mod_cast (Zk m)
    have h4τ : 0 ≤ (4: ℝ) ^ τ := by positivity
    nlinarith [vz, g1, h4τ]
  simpa [vaS] using Qm hA hS
lemma vaD
    {f: ℂ → ℂ} {r τ : ℝ} (hr: 0 ≤ r)
    (p: vab f (Set.univ: Set ℂ)) :
    (r / ‖vaa p‖) ^ τ =
      (r ^ τ) * ((‖vaa p‖⁻¹ : ℝ) ^ τ):= by
  have hp: 0 ≤ (‖vaa p‖⁻¹ : ℝ):= by positivity
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (QM (x:= r) (y:= (‖vaa p‖⁻¹ : ℝ)) (z:= τ) hr hp)
lemma vcX
    {f: ℂ → ℂ} {r τ : ℝ} (hr: 0 ≤ r) :
    (∑' p: vab f (Set.univ: Set ℂ),
        (r / ‖vaa p‖) ^ τ)
      = (r ^ τ) * ∑' p: vab f (Set.univ: Set ℂ),
          ‖vaa p‖⁻¹ ^ τ := by
  calc
    (∑' p: vab f (Set.univ: Set ℂ),
        (r / ‖vaa p‖) ^ τ)
        = ∑' p: vab f (Set.univ: Set ℂ),
            (r ^ τ) * (‖vaa p‖⁻¹ : ℝ) ^ τ := by
            refine Z4 ?_
            intro p
            exact vaD (f:= f) (τ := τ) hr p
    _ = (r ^ τ) * ∑' p: vab f (Set.univ: Set ℂ),
          ‖vaa p‖⁻¹ ^ τ := by
        simp [QK]
lemma vck
    {f: ℂ → ℂ} {r τ : ℝ} (hr: 0 ≤ r) (hτ_nonneg: 0 ≤ τ) :
    (∑' p: vab f (Set.univ: Set ℂ),
        (2: ℝ) * (r / ‖vaa p‖) ^ τ)
      ≤ (2: ℝ) * ((∑' p: vab f (Set.univ: Set ℂ),
          ‖vaa p‖⁻¹ ^ τ) + 1) * (1 + r) ^ τ := by
  set Sτ : ℝ :=
    ∑' p: vab f (Set.univ: Set ℂ), ‖vaa p‖⁻¹ ^ τ
  have u6    :
      (∑' p: vab f (Set.univ: Set ℂ),
          (2: ℝ) * (r / ‖vaa p‖) ^ τ)
        = (2: ℝ) * (r ^ τ) * Sτ := by
    calc
      (∑' p: vab f (Set.univ: Set ℂ),
          (2: ℝ) * (r / ‖vaa p‖) ^ τ)
          = (2: ℝ) * ∑' p: vab f (Set.univ: Set ℂ),
              (r / ‖vaa p‖) ^ τ := by
              simp [QK]
      _ = (2: ℝ) * ((r ^ τ) * Sτ):= by
              rw [vcX (f:= f) (τ := τ) hr]
      _ = (2: ℝ) * (r ^ τ) * Sτ := by ring
  have g8: 0 ≤ Sτ :=
    Zb (λ _ ↦ Ql (QH.2 (norm_nonneg _)) _)
  have we: r ^ τ ≤ (1 + r) ^ τ :=
    Q7 (by positivity) (by linarith) hτ_nonneg
  have hS: Sτ ≤ Sτ + 1:= by linarith
  have a4: (r ^ τ) * Sτ ≤ (1 + r) ^ τ * (Sτ + 1) :=
    Qw we hS (by linarith) (by positivity)
  rw [u6]
  have: (2: ℝ) * (r ^ τ) * Sτ ≤ (2: ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
    nlinarith [a4]
  simpa [Sτ, mul_assoc, mul_left_comm, mul_comm] using this
lemma vdd
    {f: ℂ → ℂ} {r τ : ℝ} (small: Finset (vab f (Set.univ: Set ℂ)))
    (hr: 0 ≤ r) (hτ_nonneg: 0 ≤ τ)
    (hsumτ :
      Summable (λ p: vab f (Set.univ: Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ τ)) :
    (∑ p ∈ small, (r / ‖vaa p‖) ^ τ)
      ≤ ((∑' p: vab f (Set.univ: Set ℂ),
          ‖vaa p‖⁻¹ ^ τ) + 1) * (1 + r) ^ τ := by
  set Sτ : ℝ :=
    ∑' p: vab f (Set.univ: Set ℂ), ‖vaa p‖⁻¹ ^ τ
  have kf       :
      (∑ p ∈ small, (‖vaa p‖⁻¹ : ℝ) ^ τ) ≤ Sτ := by
    have y7: ∀ p: vab f (Set.univ: Set ℂ),
        0 ≤ (‖vaa p‖⁻¹ : ℝ) ^ τ := by
      intro p
      positivity
    simpa [Sτ] using
      (ZW                   (s:= small)
        (f:= λ p: vab f (Set.univ: Set ℂ) ↦
          (‖vaa p‖⁻¹ : ℝ) ^ τ)
        (λ p _ ↦ y7 p) hsumτ)
  have ot      :
      ∑ p ∈ small, (r / ‖vaa p‖) ^ τ =
        (r ^ τ) * ∑ p ∈ small, (‖vaa p‖⁻¹ : ℝ) ^ τ := by
    simp [vaD (f:= f) (τ := τ) hr, QO]
  have we: r ^ τ ≤ (1 + r) ^ τ :=
    Q7 (by positivity) (by linarith) hτ_nonneg
  have hS: (∑ p ∈ small, (‖vaa p‖⁻¹ : ℝ) ^ τ) ≤ Sτ + 1:= by
    linarith [kf]
  have a4  :
      (r ^ τ) * (∑ p ∈ small, (‖vaa p‖⁻¹ : ℝ) ^ τ)
        ≤ (1 + r) ^ τ * (Sτ + 1) :=
    Qw we hS (by positivity) (by positivity)
  simpa [Sτ, ot, mul_assoc, mul_left_comm, mul_comm] using a4
lemma veG {x₁ x₂ x₃ x₄ A B C: ℝ}
    (h₁ : x₁ ≤ A) (h₂ : x₂ ≤ B) (h₃ : x₃ ≤ B) (h₄ : x₄ ≤ C) :
    x₁ + x₂ + x₃ + x₄ ≤ A + 2 * B + C:= by
  nlinarith
lemma vew
    {xφ x0 xm xt Cφ m q Y T: ℝ}
    (hφ : xφ ≤ Cφ * q * Y * T)
    (h0: x0 ≤ m * q * Y * T)
    (hm: xm ≤ m * q * Y * T)
    (ht: xt ≤ (2: ℝ) * Y * T) :
    xφ + x0 + xm + xt ≤ (Cφ + (2: ℝ) * m) * q * Y * T + (2: ℝ) * Y * T:= by
  have h :=
    veG hφ h0 hm ht
  have ef    :
      Cφ * (q * (Y * T)) + 2 * (m * (q * (Y * T))) + 2 * (Y * T)
        = (Cφ + (2: ℝ) * m) * (q * (Y * T)) + (2: ℝ) * (Y * T):= by
    ring
  simpa [mul_assoc, ef] using h
lemma vex (A Y T: ℝ) :
    A * Y * T + (2: ℝ) * Y * T = ((A + 2) * Y) * T:= by
  ring
lemma ven {A S T: ℝ} (hS: 0 ≤ S + 1) (hT: 0 ≤ T) :
    ((A + 2) * (S + 1)) * T ≤ ((A + 3) * (S + 1)) * T:= by
  have h: (A + 2) * (S + 1) ≤ (A + 3) * (S + 1):= by
    nlinarith
  exact Qb h hT
lemma vgd
    {f: ℂ → ℂ} {m: ℕ} {τ r: ℝ} (hr: 0 ≤ r)
    (small: Finset (vab f (Set.univ: Set ℂ))) :
    letI: DecidableEq (vab f (Set.univ: Set ℂ)):= Classical.decEq _
    let ap: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
    let b: vab f (Set.univ: Set ℂ) → ℝ :=
      λ   p ↦
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m: ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2: ℝ) * (r / ap p) ^ τ
    ∀ p, 0 ≤ b p:= by
  classical
  dsimp
  intro p
  let ap: vab f (Set.univ: Set ℂ) → ℝ := λ q ↦ ‖vaa q‖
  have dp: ap p = ‖vaa p‖ := rfl
  by_cases hp: p ∈ small
  · have hφ : 0 ≤ CartanBound.φ (r / ap p):= CartanBound.viw (t:= r / ap p)
    have g1: 0 ≤ (m: ℝ):= by exact_mod_cast (Zk m)
    have h1: 0 ≤ (1 + (r / ap p) ^ τ):= by positivity
    have: 0 ≤ CartanBound.φ (r / ap p) + (m: ℝ) * (1 + (r / ap p) ^ τ):= by
      nlinarith [hφ, g1, h1]
    simpa [dp, hp, ap] using this
  · have e9: 0 ≤ r / ap p:= QD hr (by positivity)
    have a6: 0 ≤ (r / ap p) ^ τ := Ql e9 τ
    have: 0 ≤ (2: ℝ) * (r / ap p) ^ τ := Qm (by norm_num) a6
    simpa [dp, hp, ap] using this
lemma vfM
    {f: ℂ → ℂ} {m: ℕ} {τ r: ℝ} (hr: 0 ≤ r)
    (small: Finset (vab f (Set.univ: Set ℂ)))
    (hsumτ :
      Summable (λ p: vab f (Set.univ: Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ τ)) :
    letI: DecidableEq (vab f (Set.univ: Set ℂ)):= Classical.decEq _
    let ap: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
    let b: vab f (Set.univ: Set ℂ) → ℝ :=
      λ   p ↦
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m: ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2: ℝ) * (r / ap p) ^ τ
    Summable b:= by
  classical
  dsimp
  let ap: vab f (Set.univ: Set ℂ) → ℝ := λ q ↦ ‖vaa q‖
  let b: vab f (Set.univ: Set ℂ) → ℝ :=
    λ   p ↦
      if p ∈ small then
        CartanBound.φ (r / ap p) + (m: ℝ) * (1 + (r / ap p) ^ τ)
      else
        (2: ℝ) * (r / ap p) ^ τ
  have hb: Summable b:= by
    let b₁ : vab f (Set.univ: Set ℂ) → ℝ :=
      λ   p ↦
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m: ℝ) * (1 + (r / ap p) ^ τ)
        else 0
    let b₂ : vab f (Set.univ: Set ℂ) → ℝ :=
      λ p ↦ if p ∈ small then 0 else (2: ℝ) * (r / ap p) ^ τ
    have jj: b = λ p ↦ b₁ p + b₂ p:= by
      funext p
      by_cases hp: p ∈ small <;> simp [b, b₁, b₂, hp]
    have uw  : Summable b₁ := by
      simpa [b₁] using
        vaL small
          (λ p ↦ CartanBound.φ (r / ap p) + (m: ℝ) * (1 + (r / ap p) ^ τ))
    have uv  : Summable b₂ := by
      have c3     :
          Summable (λ p ↦
            (2: ℝ) * (r ^ τ) * (‖vaa p‖⁻¹ ^ τ)) :=
        hsumτ.mul_left ((2: ℝ) * (r ^ τ))
      refine QE
        (λ   p ↦  by
          by_cases hp: p ∈ small
          · simp [b₂, hp]
          · have: 0 ≤ (2: ℝ) * (r / ap p) ^ τ := by positivity
            simpa [b₂, hp] using this)
        (λ p ↦ ?_) c3
      by_cases hp: p ∈ small
      · have: 0 ≤ (2: ℝ) * (r ^ τ) * (‖vaa p‖⁻¹ ^ τ):= by positivity
        simpa [b₂, hp] using this
      · have xd: (r / ap p) ^ τ = (r ^ τ) * (‖vaa p‖⁻¹ ^ τ):= by
          simpa [ap] using vaD (f:= f) (τ := τ) hr p
        simp [b₂, hp, xd, mul_assoc, mul_left_comm, mul_comm]
    simpa [jj] using uw.add uv
  refine hb.congr ?_
  intro p
  by_cases hp: p ∈ small <;> simp [b, ap, hp]
lemma vgy
    {f: ℂ → ℂ} {τ R: ℝ} (hRpos: 0 < R) (hτ_nonneg: 0 ≤ τ)
    (small: Finset (vab f (Set.univ: Set ℂ)))
    (j4: ∀ p ∈ small, ‖vaa p‖ ≤ 4 * R)
    (hsumτ :
      Summable
        (λ   p: vab f (Set.univ: Set ℂ) ↦
          ‖vaa p‖⁻¹ ^ τ)) :
    (small.card: ℝ)
      ≤ (4 * R) ^ τ
          * ((∑' p: vab f (Set.univ: Set ℂ),
                ‖vaa p‖⁻¹ ^ τ) + 1):= by
  classical
  set Sτ : ℝ :=
    ∑' p: vab f (Set.univ: Set ℂ), ‖vaa p‖⁻¹ ^ τ
  have c8:      (∑ p ∈ small, ‖vaa p‖⁻¹ ^ τ) ≤ Sτ := by
    have y7  :
        ∀ p: vab f (Set.univ: Set ℂ),
          0 ≤ ‖vaa p‖⁻¹ ^ τ := by
      intro p
      exact Ql (QH.2 (norm_nonneg _)) _
    simpa [Sτ] using
      (ZW                   (s:= small)
        (f:= λ p: vab f (Set.univ: Set ℂ) ↦
          ‖vaa p‖⁻¹ ^ τ)
        (λ p _ ↦ y7 p) hsumτ)
  have ir        :
      (small.card: ℝ) ≤ ∑ p ∈ small, (4 * R) ^ τ * ‖vaa p‖⁻¹ ^ τ := by
    have mx: (small.card: ℝ) = ∑ p ∈ small, (1: ℝ):= by simp
    rw [mx]
    refine Qt (λ p hp ↦ ?_)
    have et: ‖vaa p‖ ≤ 4 * R:= j4 p hp
    have dp: 0 < ‖vaa p‖ :=
      Qj.2 (vao p)
    have e9: (1: ℝ) ≤ (4 * R) / ‖vaa p‖ := by
      exact (le_div_iff₀ dp).2 (by simpa [mul_one] using et)
    have: (1: ℝ) ≤ ((4 * R) / ‖vaa p‖) ^ τ :=
      Xo e9 hτ_nonneg
    have a3   :
        ((4 * R) / ‖vaa p‖) ^ τ =
          (4 * R) ^ τ * (‖vaa p‖)⁻¹ ^ τ := by
      have h4: 0 ≤ (4 * R: ℝ):= by nlinarith [Qg hRpos]
      have ha: 0 ≤ (‖vaa p‖ : ℝ)⁻¹ := by positivity
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (QM            (x:= (4 * R: ℝ))
          (y:= (‖vaa p‖ : ℝ)⁻¹) (z:= τ) h4 ha)
    have: (1: ℝ) ≤ (4 * R) ^ τ * ‖vaa p‖⁻¹ ^ τ := by
      simpa [a3] using this
    exact this
  have yp :
      (small.card: ℝ) ≤ (4 * R) ^ τ * (∑ p ∈ small, ‖vaa p‖⁻¹ ^ τ):= by
    simpa [QO] using ir
  have gs: (small.card: ℝ) ≤ (4 * R) ^ τ * Sτ := by
    exact yp.trans (Qa c8 (by positivity))
  have fv: (4 * R) ^ τ * Sτ ≤ (4 * R) ^ τ * (Sτ + 1):= by
    refine Qa ?_ (by positivity)
    linarith
  have: (small.card: ℝ) ≤ (4 * R) ^ τ * (Sτ + 1):= gs.trans fv
  simpa [Sτ, add_comm, add_left_comm, add_assoc, mul_assoc] using this
lemma vgW
    {τ R r: ℝ} (hRpos: 0 < R) (hrpos: 0 < r) (hR_le_r: R ≤ r) (hτ_nonneg: 0 ≤ τ) :
    (4 * R) ^ τ ≤ (4: ℝ) ^ τ * (1 + r) ^ τ := by
  have ne: R ≤ 1 + r:= by linarith [hR_le_r, Qg hrpos]
  have uz: 0 ≤ (4 * R: ℝ):= by nlinarith [Qg hRpos]
  have: (4 * R) ^ τ ≤ (4 * (1 + r)) ^ τ := by
    refine Q7 uz ?_ hτ_nonneg
    nlinarith [ne]
  have a1: (4 * (1 + r)) ^ τ = (4: ℝ) ^ τ * (1 + r) ^ τ := by
    have h4: 0 ≤ (4: ℝ):= by norm_num
    have h1: 0 ≤ (1 + r: ℝ):= by positivity
    simpa [mul_assoc] using
      (QM (x:= (4: ℝ)) (y:= (1 + r: ℝ)) (z:= τ) h4 h1)
  simpa [a1] using this
open scoped Classical in
theorem vgb
    {f: ℂ → ℂ} {m: ℕ} {τ R r: ℝ}
    (hRpos: 0 < R)
    (hrpos: 0 < r)
    (hR_le_r: R ≤ r)
    (hτ_nonneg: 0 ≤ τ)
    (smallSet: Set (vab f (Set.univ: Set ℂ)))
    (hsmall_fin: smallSet.Finite)
    (hsmallSet :
      smallSet = {p: vab f (Set.univ: Set ℂ) | ‖vaa p‖ ≤ 4 * R})
    (hsumτ :
      Summable (λ p: vab f (Set.univ: Set ℂ) ↦ ‖vaa p‖⁻¹ ^ τ))
    (hr_phi :
      let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
      let a: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
      (∑ p ∈ small, CartanBound.φ (r / a p)) ≤ CartanBound.Cφ * (small.card: ℝ)) :
    let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
    letI: DecidableEq (vab f (Set.univ: Set ℂ)):= Classical.decEq _
    let ap: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
    let b: vab f (Set.univ: Set ℂ) → ℝ :=
      λ   p ↦
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m: ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2: ℝ) * (r / ap p) ^ τ
    let Sτ : ℝ := ∑' p: vab f (Set.univ: Set ℂ), ‖vaa p‖⁻¹ ^ τ
    let Cprod: ℝ := vaS m τ Sτ
    ∀ s: Finset (vab f (Set.univ: Set ℂ)),
      (∑ p ∈ s, b p) ≤ Cprod * (1 + r) ^ τ := by
  classical
  intro small ap b Sτ Cprod s
  have hr: 0 ≤ r:= Qg hrpos
  have g8: 0 ≤ Sτ :=
    Zb (λ _ ↦ Ql (QH.2 (norm_nonneg _)) _)
  have ed: ∀ p, p ∈ small ↔ p ∈ smallSet:= by
    intro p
    simp [small, hsmall_fin.mem_toFinset]
  have kv :
      (∑ p ∈ small, CartanBound.φ (r / ap p)) ≤ CartanBound.Cφ * (small.card: ℝ):= by
    simpa [small, ap] using hr_phi
  have ji: ∀ p, 0 ≤ b p:= by
    simpa [ap, b] using (vgd (f:= f) (m:= m) (τ := τ) (r:= r) hr small)
  have s0: Summable b:= by
    simpa [ap, b] using
      (vfM (f:= f) (m:= m) (τ := τ) (r:= r) hr small hsumτ)
  have cq: ∀ p ∈ small, ‖vaa p‖ ≤ 4 * R:= by
    intro p hp
    have: p ∈ smallSet:= (ed p).1 hp
    simpa [hsmallSet] using this
  have j9: (small.card: ℝ) ≤ (4 * R) ^ τ * (Sτ + 1):= by
    simpa [Sτ, mul_assoc, add_assoc, add_left_comm, add_comm] using
      (vgy (f:= f) (τ := τ) (R:= R) hRpos hτ_nonneg small cq hsumτ)
  have xi: (4 * R) ^ τ ≤ (4: ℝ) ^ τ * (1 + r) ^ τ :=
    vgW (τ := τ) (R:= R) (r:= r) hRpos hrpos hR_le_r hτ_nonneg
  have jg : (small.card: ℝ) ≤ (4: ℝ) ^ τ * (1 + r) ^ τ * (Sτ + 1):= by
    have: (4 * R) ^ τ * (Sτ + 1) ≤ (4: ℝ) ^ τ * (1 + r) ^ τ * (Sτ + 1):= by
      exact Qb xi (by linarith [g8])
    exact Qc j9 this
  have fs         :
      (∑' p: vab f (Set.univ: Set ℂ), b p) ≤ Cprod * (1 + r) ^ τ := by
    let bφ : vab f (Set.univ: Set ℂ) → ℝ :=
      λ p ↦ if p ∈ small then CartanBound.φ (r / ap p) else 0
    let b0: vab f (Set.univ: Set ℂ) → ℝ :=
      λ p ↦ if p ∈ small then (m: ℝ) else 0
    let bmτ : vab f (Set.univ: Set ℂ) → ℝ :=
      λ p ↦ if p ∈ small then (m: ℝ) * (r / ap p) ^ τ else 0
    let bt: vab f (Set.univ: Set ℂ) → ℝ :=
      λ p ↦ (2: ℝ) * (r / ap p) ^ τ
    have bu: ∀ p, b p ≤ bφ p + b0 p + bmτ p + bt p:= by
      intro p
      by_cases hp: p ∈ small
      · have e9: 0 ≤ r / ap p:= QD hr (by positivity)
        have hx: 0 ≤ (r / ap p) ^ τ := Ql e9 τ
        have a0: 0 ≤ (2: ℝ) * (r / ap p) ^ τ := Qm (by norm_num) hx
        simp [b, bφ, b0, bmτ, bt, hp]
        nlinarith
      · simp [b, bφ, b0, bmτ, bt, hp]
    have ii:        Summable (λ p ↦ bφ p + b0 p + bmτ p + bt p):= by
      have t5: Summable bφ := by
        simpa [bφ] using vaL small (λ p ↦ CartanBound.φ (r / ap p))
      have t7: Summable b0:= by
        simpa [b0] using vaL small (λ _ ↦ (m: ℝ))
      have p6: Summable bmτ := by
        simpa [bmτ] using vaL small (λ p ↦ (m: ℝ) * (r / ap p) ^ τ)
      have t6:       Summable bt:= by
        have c3: Summable (λ p ↦
            (2: ℝ) * (r ^ τ) * (‖vaa p‖⁻¹ ^ τ)) :=
          hsumτ.mul_left ((2: ℝ) * (r ^ τ))
        refine c3.congr ?_
        intro p
        simp [bt, ap, vaD (f:= f) (τ := τ) hr p,
          mul_assoc, mul_left_comm, mul_comm]
      have h' : Summable (λ p ↦ bφ p + b0 p + (bmτ p + bt p)) :=
        (t5.add t7).add (p6.add t6)
      simpa [add_assoc] using h'
    have s3       :
        (∑' p: vab f (Set.univ: Set ℂ), b p)
          ≤ ∑' p: vab f (Set.univ: Set ℂ), (bφ p + b0 p + bmτ p + bt p) :=
      (hasSum_le bu s0.hasSum ii.hasSum)
    have jy       :
        (∑' p: vab f (Set.univ: Set ℂ), bφ p)
          = ∑ p ∈ small, CartanBound.φ (r / ap p):= by
      classical
      simpa [bφ] using vdv small (λ p ↦ CartanBound.φ (r / ap p))
    have ka       :
        (∑' p: vab f (Set.univ: Set ℂ), b0 p)
          = (m: ℝ) * (small.card: ℝ):= by
      classical
      have: (∑' p: vab f (Set.univ: Set ℂ), b0 p) = ∑ p ∈ small, (m: ℝ):= by
        simpa [b0] using vdv small (λ _ ↦ (m: ℝ))
      simp [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have gl        :
        (∑' p: vab f (Set.univ: Set ℂ), bmτ p)
          = (m: ℝ) * ∑ p ∈ small, (r / ap p) ^ τ := by
      classical
      have :
          (∑' p: vab f (Set.univ: Set ℂ), bmτ p)
            = ∑ p ∈ small, (m: ℝ) * (r / ap p) ^ τ := by
        simpa [bmτ] using vdv small (λ p ↦ (m: ℝ) * (r / ap p) ^ τ)
      simp [this, QO]
    have jz       :
        (∑' p: vab f (Set.univ: Set ℂ), bt p)
          ≤ (2: ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
      simpa [bt, ap, Sτ] using
        vck (f:= f) (τ := τ) hr hτ_nonneg
    have o6 :
        (∑ p ∈ small, (r / ap p) ^ τ) ≤ (Sτ + 1) * (1 + r) ^ τ := by
      simpa [ap, Sτ] using
        vdd (f:= f) (τ := τ) small hr hτ_nonneg hsumτ
    have g1: 0 ≤ (m: ℝ):= by exact_mod_cast (Zk m)
    have vz : 0 ≤ CartanBound.Cφ := Qg CartanBound.vij
    have hS: 0 ≤ Sτ + 1:= by linarith [g8]
    have w5             :
        (∑' p: vab f (Set.univ: Set ℂ), (bφ p + b0 p + bmτ p + bt p))
          ≤ (((CartanBound.Cφ + (2: ℝ) * m) * (4: ℝ) ^ τ + 2) * (Sτ + 1))
              * (1 + r) ^ τ := by
      have wh    :
          (∑' p: vab f (Set.univ: Set ℂ), bφ p)
            ≤ CartanBound.Cφ * (small.card: ℝ):= by
        simpa [jy] using kv
      have vc     :
          (∑' p: vab f (Set.univ: Set ℂ), b0 p)
            ≤ (m: ℝ) * (small.card: ℝ):= by
        simp [ka]
      have qe      :
          (∑' p: vab f (Set.univ: Set ℂ), bmτ p) ≤
            (m: ℝ) * (4: ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have h0 :
            (∑' p: vab f (Set.univ: Set ℂ), bmτ p)
              ≤ (m: ℝ) * ((Sτ + 1) * (1 + r) ^ τ):= by
          have a1:= Qa o6 g1
          simpa [gl, mul_assoc, mul_left_comm, mul_comm] using a1
        have h1: (1: ℝ) ≤ (4: ℝ) ^ τ :=
          Xo (by norm_num) hτ_nonneg
        have sk     :
            (m: ℝ) * ((Sτ + 1) * (1 + r) ^ τ)
              ≤ (m: ℝ) * (4: ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
          have b3: 0 ≤ (m: ℝ) * ((Sτ + 1) * (1 + r) ^ τ):= by
            have: 0 ≤ (Sτ + 1) * (1 + r) ^ τ := by positivity
            exact Qm g1 this
          simpa [mul_assoc, mul_left_comm, mul_comm] using (Qb h1 b3)
        exact h0.trans sk
      have ux     :
          (∑' p: vab f (Set.univ: Set ℂ), bt p)
            ≤ (2: ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using jz
      have d7     :
          (∑' p: vab f (Set.univ: Set ℂ), (bφ p + b0 p + bmτ p + bt p))
            = (∑' p, bφ p) + (∑' p, b0 p) + (∑' p, bmτ p) + (∑' p, bt p):= by
        classical
        have t5: Summable bφ := by
          simpa [bφ] using vaL small (λ p ↦ CartanBound.φ (r / ap p))
        have t7: Summable b0:= by
          simpa [b0] using vaL small (λ _ ↦ (m: ℝ))
        have p6: Summable bmτ := by
          simpa [bmτ] using vaL small (λ p ↦ (m: ℝ) * (r / ap p) ^ τ)
        have t6:       Summable bt:= by
          have c3     :
              Summable
                (λ   p: vab f (Set.univ: Set ℂ) ↦
                  (2: ℝ) * (r ^ τ) * ((‖vaa p‖⁻¹ : ℝ) ^ τ)) :=
            hsumτ.mul_left ((2: ℝ) * (r ^ τ))
          refine c3.congr ?_
          intro p
          simp [bt, ap, vaD (f:= f) (τ := τ) hr p,
            mul_assoc, mul_left_comm, mul_comm]
        exact viE bφ b0 bmτ bt t5 t7 p6 t6
      have v7 :
          (small.card: ℝ) ≤ (4: ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using jg
      have qx     :
          (∑' p: vab f (Set.univ: Set ℂ), bφ p) ≤
            CartanBound.Cφ * (4: ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have: CartanBound.Cφ * (small.card: ℝ) ≤
            CartanBound.Cφ * ((4: ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ) :=
          Qa v7 vz
        exact wh.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)
      have qh      :
          (∑' p: vab f (Set.univ: Set ℂ), b0 p) ≤
            (m: ℝ) * (4: ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have: (m: ℝ) * (small.card: ℝ) ≤ (m: ℝ) * ((4: ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ) :=
          Qa v7 g1
        exact vc.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)
      have u5              :
          (∑' p: vab f (Set.univ: Set ℂ), (bφ p + b0 p + bmτ p + bt p))
            ≤ (CartanBound.Cφ + (2: ℝ) * m) * (4: ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ
              + (2: ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
        rw [d7]
        set Y: ℝ := Sτ + 1 with hY
        set T: ℝ := (1 + r) ^ τ with hT
        have qw     :
            (∑' p: vab f (Set.univ: Set ℂ), bφ p)
              ≤ CartanBound.Cφ * (4: ℝ) ^ τ * Y * T:= by
          simpa [hY, hT, mul_assoc] using qx
        have qg      :
            (∑' p: vab f (Set.univ: Set ℂ), b0 p)
              ≤ (m: ℝ) * (4: ℝ) ^ τ * Y * T:= by
          simpa [hY, hT, mul_assoc] using qh
        have my       :
            (∑' p: vab f (Set.univ: Set ℂ), bmτ p)
              ≤ (m: ℝ) * (4: ℝ) ^ τ * Y * T:= by
          simpa [hY, hT, mul_assoc] using qe
        have qd :
            (∑' p: vab f (Set.univ: Set ℂ), bt p) ≤ (2: ℝ) * Y * T:= by
          simpa [hY, hT, mul_assoc] using ux
        have e8 :=
          vew
            (q:= (4: ℝ) ^ τ) qw qg my qd
        simpa [Y, T, add_assoc] using e8
      have ef    :
          (CartanBound.Cφ + (2: ℝ) * m) * (4: ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ
              + (2: ℝ) * (Sτ + 1) * (1 + r) ^ τ
            = (((CartanBound.Cφ + (2: ℝ) * m) * (4: ℝ) ^ τ + 2) * (Sτ + 1)) * (1 + r) ^ τ := by
        exact vex
          ((CartanBound.Cφ + (2: ℝ) * m) * (4: ℝ) ^ τ) (Sτ + 1) ((1 + r) ^ τ)
      rw [← ef]
      exact u5
    have qt      :
        (((CartanBound.Cφ + (2: ℝ) * m) * (4: ℝ) ^ τ + 2) * (Sτ + 1)) * (1 + r) ^ τ
          ≤ Cprod * (1 + r) ^ τ := by
      simpa [Cprod, vaS, mul_assoc, mul_left_comm, mul_comm] using
        ven
          (A:= (CartanBound.Cφ + (2: ℝ) * m) * (4: ℝ) ^ τ)
          (S:= Sτ) (T:= (1 + r) ^ τ) hS (by positivity)
    exact (Qc (Qc s3 w5) qt)
  have cp :
      (∑ p ∈ s, b p) ≤ (∑' p: vab f (Set.univ: Set ℂ), b p):= by
    simpa using
      (ZW (s:= s) (f:= b) (λ p _ ↦ ji p) s0)
  exact cp.trans fs
end Complex.Hadamard
end
end
section
noncomputable section
open scoped BigOperators
open Filter Finset Real Topology
lemma Finset.vhY {α : Type} (s: Finset α) (a: α → ℝ) (b: α → ℝ)
    (ha: ∀ x ∈ s, 0 ≤ a x) (o0: ∀ x ∈ s, a x ≤ Real.exp (b x)) :
    (∏ x ∈ s, a x) ≤ Real.exp (∑ x ∈ s, b x):= by
  calc
    (∏ x ∈ s, a x) ≤ ∏ x ∈ s, Real.exp (b x):= Finset.prod_le_prod ha o0
    _ = Real.exp (∑ x ∈ s, b x):= by
      simpa using (Real.exp_sum (s:= s) (f:= b)).symm
lemma vft {α : Type} {f: α → ℝ} {a: ℝ}
    (hf: HasProd f a (SummationFilter.unconditional α))
    {B: ℝ} (hB: ∀ s: Finset α, (∏ x ∈ s, f x) ≤ Real.exp B) :
    a ≤ Real.exp B :=
  hasProd_le_of_prod_le (L:= (SummationFilter.unconditional α)) hf hB
lemma vfr {α : Type} {fac: α → ℂ} {F: ℂ}
    (f3: HasProd fac F (SummationFilter.unconditional α)) (hF: F ≠ 0) :
    HasProd (λ x ↦ (fac x)⁻¹) (F⁻¹) (SummationFilter.unconditional α):= by
  change
    Tendsto (λ s: Finset α ↦ ∏ x ∈ s, (fac x)⁻¹)
      (SummationFilter.unconditional α).filter (𝓝 (F⁻¹))
  have d3    :
      Tendsto (λ s: Finset α ↦ ∏ x ∈ s, fac x)
        (SummationFilter.unconditional α).filter (𝓝 F):= by
    simpa [HasProd] using f3
  have c1   :
      Tendsto (λ s: Finset α ↦ (∏ x ∈ s, fac x)⁻¹)
        (SummationFilter.unconditional α).filter (𝓝 (F⁻¹)) :=
    d3.inv₀ hF
  refine c1.congr' (Qe ?_)
  intro s
  simp [XD]
lemma vez {α : Type} {fac: α → ℂ} {F: ℂ}
    (f3: HasProd fac F (SummationFilter.unconditional α)) (hF: F ≠ 0) :
    HasProd (λ x ↦ ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α):= by
  change
    Tendsto (λ s: Finset α ↦ ∏ x ∈ s, ‖(fac x)⁻¹‖)
      (SummationFilter.unconditional α).filter (𝓝 ‖F⁻¹‖)
  have a5:= (vfr f3 hF).norm
  refine a5.congr' (Qe ?_)
  intro s
  simp [norm_inv, XD]
lemma vcI {α : Type} {fac: α → ℂ} {F: ℂ}
    (f3: HasProd fac F (SummationFilter.unconditional α))
    (b: α → ℝ) (B: ℝ)
    (e7: ∀ x, ‖(fac x)⁻¹‖ ≤ Real.exp (b x))
    (c4: ∀ s: Finset α, (∑ x ∈ s, b x) ≤ B) :
    ‖F⁻¹‖ ≤ Real.exp B:= by
  by_cases hF: F = 0
  · subst hF
    simpa using exp_nonneg B
  have a5 :
      HasProd (λ x ↦ ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α) :=
    vez f3 hF
  have d3: ∀ s: Finset α, (∏ x ∈ s, ‖(fac x)⁻¹‖) ≤ Real.exp B:= by
    intro s
    have h0: ∀ x ∈ s, 0 ≤ ‖(fac x)⁻¹‖ := by intro _ _; positivity
    have h1: (∏ x ∈ s, ‖(fac x)⁻¹‖) ≤ Real.exp (∑ x ∈ s, b x):= by
      refine Finset.vhY s (a:= λ x ↦ ‖(fac x)⁻¹‖) (b:= b) h0 ?_
      intro x hx
      simpa using e7 x
    have h2: Real.exp (∑ x ∈ s, b x) ≤ Real.exp B :=
      Qq.2 (c4 s)
    exact h1.trans h2
  exact vft a5 d3
end
end
section
open Metric
namespace Complex
theorem vef {f: ℂ → ℂ} {M r R: ℝ}
    (hf: AnalyticOnNhd ℂ f (Metric.closedBall (0: ℂ) R))
    (hr: 0 < r) (c0: r < R) (hM: 0 < M) (i7: f 0 = 0)
    (fk: ∀ w, ‖w‖ ≤ R → (f w).re ≤ M) {z: ℂ} (hz: ‖z‖ ≤ r) :
    ‖f z‖ ≤ 2 * M * r / (R - r):= by
  have hR: 0 < R:= X3 hr c0
  have c7: z ∈ Metric.ball (0: ℂ) R:= by
    rw [QT, dist_zero_right]
    exact hz.trans_lt c0
  have pv: DifferentiableOn ℂ f (Metric.ball (0: ℂ) R):= by
    intro w hw
    have rt : w ∈ Metric.closedBall (0: ℂ) R:= ball_subset_closedBall hw
    exact (hf w rt).differentiableAt.differentiableWithinAt
  have ub: Set.MapsTo f (Metric.ball (0: ℂ) R) {w | w.re ≤ M} := by
    intro w hw
    simp only [Set.mem_ofPred_eq]
    have rt : ‖w‖ < R:= by simpa [QT, dist_zero_right] using hw
    exact fk w rt.le
  have hbc :=
    borelCaratheodory_zero hM pv ub hR c7 i7
  have ao: ‖z‖ < R:= by
    rw [QT, dist_zero_right] at c7
    exact c7
  have ey: ‖z‖ / (R - ‖z‖) ≤ r / (R - r):= by
    have xf: 0 < R - r:= XE.mpr c0
    have t3: 0 < R - ‖z‖ := XE.mpr ao
    rw [div_le_div_iff₀ t3 xf]
    nlinarith [hz, norm_nonneg z]
  have hM' : 0 ≤ 2 * M:= Qm (by norm_num) (Qg hM)
  calc ‖f z‖
      ≤ 2 * M * ‖z‖ / (R - ‖z‖):= hbc
    _ ≤ 2 * M * (r / (R - r)):= by
        simpa [Q0] using Qa ey hM'
    _ = 2 * M * r / (R - r):= by ring
end Complex
end
section
noncomputable section
namespace Complex
namespace Hadamard
open Complex Real BigOperators Finset Set Filter Topology Metric
open scoped Topology
theorem vdq {H: ℂ → ℂ} {n: ℕ}
    (hH: Differentiable ℂ H)
    (d9: ∀ z, H z ≠ 0)
    (qi: ∃ C > 0, ∀ z, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ n)) :
    ∃ P: Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z, H z = Complex.exp (Polynomial.eval z P):= by
  classical
  rcases qi with ⟨C, d4, hC⟩
  let L: ℂ → ℂ := λ z ↦ deriv H z / H z
  have px: Differentiable ℂ (deriv H):= by
    intro z
    exact ((hH.analyticAt z).deriv).differentiableAt
  have hL: Differentiable ℂ L:= by
    simpa [L] using! (px.div hH d9)
  let h: ℂ → ℂ := λ z ↦ Complex.wedgeIntegral (0: ℂ) z L
  have s7: ∀ z, HasDerivAt h (L z) z:= by
    intro z
    let r: ℝ := ‖z‖ + 1
    have hrpos: 0 < r:= by
      dsimp [r]; linarith [norm_nonneg z]
    have c7: z ∈ Metric.ball (0: ℂ) r:= by
      have: dist z (0: ℂ) < r:= by simp [r, dist_zero_right]
      simpa [QT] using this
    have mw: Complex.IsConservativeOn L (Metric.ball (0: ℂ) r) :=
      (hL.differentiableOn).isConservativeOn
    have b4: ContinuousOn L (Metric.ball (0: ℂ) r) :=
      hL.continuous.continuousOn
    simpa [h, r] using mw.hasDerivAt_wedgeIntegral (f_cont:= b4) (hz:= c7)
  have hh: Differentiable ℂ h:= λ z ↦ (s7 z).differentiableAt
  have a67: ∀ z, deriv h z = L z:= λ z ↦ (s7 z).deriv
  let k: ℂ → ℂ := λ z ↦ h z + Complex.log (H 0)
  have hk: Differentiable ℂ k:= hh.add_const (Complex.log (H 0))
  have il:     ∀ z, H z = Complex.exp (k z):= by
    let F: ℂ → ℂ := λ z ↦ Complex.exp (k z) / H z
    have nj:       ∀ z, deriv F z = 0:= by
      intro z
      have vq: HasDerivAt H (deriv H z) z:= (hH z).hasDerivAt
      have tl: HasDerivAt k (L z) z:= by
        have ts: HasDerivAt h (L z) z:= s7 z
        simpa [k, L] using ts.add_const (Complex.log (H 0))
      have nl: HasDerivAt (λ w ↦ Complex.exp (k w)) (Complex.exp (k z) * L z) z :=
        (HasDerivAt.cexp tl)
      have a84:= (HasDerivAt.div nl vq (d9 z))
      have :
          deriv F z =
            ((Complex.exp (k z) * L z) * H z - Complex.exp (k z) * deriv H z) / (H z) ^ 2:= by
        simpa [F] using! a84.deriv
      rw [this]
      have eu :
          (Complex.exp (k z) * L z) * H z - Complex.exp (k z) * deriv H z = 0:= by
        dsimp [L]
        field_simp [d9 z]
        ring
      simp [eu]
    have qr: Differentiable ℂ F:= (hk.cexp).div hH d9
    have nk: ∀ z, F z = F 0:= by
      intro z
      exact is_const_of_deriv_eq_zero qr nj z 0
    have hF0: F 0 = 1:= by
      have hh0: h 0 = 0:= by simp [h, Complex.wedgeIntegral]
      have di: k 0 = Complex.log (H 0):= by simp [k, hh0]
      have hH0: H 0 ≠ 0:= d9 0
      simp [F, di, Complex.exp_log hH0, hH0]
    intro z
    have: F z = 1:= by simpa [hF0] using (nk z)
    have jm: H z ≠ 0:= d9 z
    have: Complex.exp (k z) / H z = 1:= by simpa [F] using this
    have: Complex.exp (k z) = H z:= by
      field_simp [jm] at this
      simpa using this
    exact this.symm
  have ct:          ∀ z, (k z).re ≤ C * (1 + ‖z‖) ^ n:= by
    intro z
    have jm: H z ≠ 0:= d9 z
    have a0: 0 < ‖H z‖ := Qj.mpr jm
    have m7: Real.log ‖H z‖ ≤ C * (1 + ‖z‖) ^ n:= by
      have:= Qk a0 (hC z)
      simpa [XL] using this
    have x3: Real.log ‖H z‖ = (k z).re:= by
      have: ‖H z‖ = Real.exp (k z).re:= by
        simpa [il z] using (Complex.norm_exp (k z))
      calc
        Real.log ‖H z‖ = Real.log (Real.exp (k z).re):= by simp [this]
        _ = (k z).re:= by simp
    simpa [x3] using m7
  have j7:                       ∀ m: ℕ, n < m → iteratedDeriv m k 0 = 0:= by
    intro m hm
    have bk : 0 < (m - n: ℕ):= Wo hm
    have b95: m - n ≠ 0:= (Wb.1 bk)
    let f: ℂ → ℂ := λ z ↦ k z - k 0
    have hf: Differentiable ℂ f:= hk.sub_const (k 0)
    have i7: f 0 = 0:= by simp [f]
    have cu:          ∀ R: ℝ, 0 < R →
        ∀ z, ‖z‖ ≤ R → (f z).re ≤ C * (1 + R) ^ n + ‖k 0‖ := by
      intro R hRpos z ao
      have tj: (k z).re ≤ C * (1 + ‖z‖) ^ n:= ct z
      have a53 : (k z).re ≤ C * (1 + R) ^ n:= by
        have h1: (1 + ‖z‖ : ℝ) ≤ 1 + R:= by linarith
        have a6: (1 + ‖z‖ : ℝ) ^ n ≤ (1 + R) ^ n :=
          pow_le_pow_left₀ (by linarith [norm_nonneg z]) h1 n
        exact tj.trans (Qa a6 (Qg d4))
      have a77: -(k 0).re ≤ ‖k 0‖ := by
        have h9: |(k 0).re| ≤ ‖k 0‖ := Zm (k 0)
        have a44: -(k 0).re ≤ |(k 0).re| := by simpa using (neg_le_abs (k 0).re)
        exact a44.trans h9
      have: (f z).re ≤ C * (1 + R) ^ n + ‖k 0‖ := by
        have: (f z).re = (k z).re - (k 0).re:= by simp [f, sub_eq_add_neg]
        nlinarith [this, a53, a77]
      exact this
    have t0:               ∀ R: ℝ, 0 < R →
        ∀ z, ‖z‖ ≤ R / 2 → ‖f z‖ ≤ 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1):= by
      intro R hRpos z hz
      have cg: 0 < R / 2:= by nlinarith
      have c0: R / 2 < R:= by nlinarith
      have zt: 0 < (C * (1 + R) ^ n + ‖k 0‖ + 1):= by
        have: 0 ≤ C * (1 + R) ^ n:= by
          refine Qm (Qg d4) ?_
          exact QQ (by linarith) _
        nlinarith [this, norm_nonneg (k 0)]
      have pw: AnalyticOnNhd ℂ f (Metric.closedBall 0 R):= by
        intro w _hw
        exact (hf.analyticAt w)
      have fk: ∀ w, ‖w‖ ≤ R → (f w).re ≤ (C * (1 + R) ^ n + ‖k 0‖ + 1):= by
        intro w hw
        have:= cu R hRpos w hw
        linarith
      have yw :=
        vef (f:= f) (r:= R / 2) (R:= R)
          (M:= (C * (1 + R) ^ n + ‖k 0‖ + 1))
          pw cg c0 zt i7 fk (z:= z) hz
      have c3     :
          2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) * (R / 2) / (R - R / 2)
            = 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1):= by
        field_simp [hRpos.ne'] ; ring
      simpa [c3] using yw
    have qu:      ∀ R: ℝ, 0 < R →
        ‖iteratedDeriv m f 0‖ ≤
          (m.factorial: ℝ) * (2 * (C * (1 + R) ^ n + ‖k 0‖ + 1)) / (R / 2) ^ m:= by
      intro R hRpos
      have cg: 0 < R / 2:= by nlinarith
      have cv: DiffContOnCl ℂ f (Metric.ball (0: ℂ) (R / 2)):= hf.diffContOnCl
      have z8            :
          ∀ z ∈ Metric.sphere (0: ℂ) (R / 2),
            ‖f z‖ ≤ 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1):= by
        intro z hz
        have m3 : ‖z‖ ≤ R / 2:= by
          simpa [X7, dist_zero_right] using (QA hz)
        exact t0 R hRpos z m3
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n:= m) (c:= (0: ℂ))
          (R:= R / 2) (C:= 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1))
          (hR:= cg) cv z8)
    have fm:         iteratedDeriv m f 0 = 0:= by
      by_contra d5
      have ha: 0 < ‖iteratedDeriv m f 0‖ := Qj.2 d5
      let RHS: ℝ → ℝ := λ R ↦
        (m.factorial: ℝ) * (2 * (C * (1 + R) ^ n + ‖k 0‖ + 1)) / (R / 2) ^ m
      have pm: ∀ R: ℝ, 0 < R → ‖iteratedDeriv m f 0‖ ≤ RHS R:= by
        intro R hRpos
        simpa [RHS] using qu R hRpos
      have cf:           Tendsto RHS atTop (𝓝 0):= by
        let K: ℝ := ‖k 0‖ + 1
        have ex: 0 < m:= Q3 (Zk n) hm
        have g1: m ≠ 0:= QI ex
        have sl:     Tendsto (λ R: ℝ ↦ R ^ n / (R / 2) ^ m) atTop (𝓝 0):= by
          have bn :
              (λ R: ℝ ↦ R ^ n / (R / 2) ^ m) = λ R: ℝ ↦ (2: ℝ) ^ m * (R ^ n / R ^ m):= by
            funext R
            simp [div_eq_mul_inv, mul_pow, mul_assoc, mul_comm]
          have e8:    Tendsto (λ R: ℝ ↦ R ^ n / R ^ m) atTop (𝓝 0):= by
            have hp: m - n ≠ 0:= (Wb.1 (Wo hm))
            have bi : Tendsto (λ R: ℝ ↦ (R ^ (m - n))⁻¹) atTop (𝓝 0):= by
              simpa using (tendsto_pow_neg_atTop (𝕜 := ℝ) (n:= m - n) hp)
            have b8:  (λ   R: ℝ ↦  (R ^ (m - n))⁻¹) =ᶠ[atTop] λ   R: ℝ ↦  R ^ n / R ^ m:= by
              have a82  : (λ R: ℝ ↦ R ^ n / R ^ m) =ᶠ[atTop] λ R: ℝ ↦ (R ^ (m - n))⁻¹ := by
                filter_upwards [eventually_ne_atTop (0: ℝ)] with R hR
                have a4: n ≤ m:= Qg hm
                have yb: n + (m - n) = m:= Nat.add_sub_of_le a4
                have b6: R ^ n ≠ 0:= Zh n hR
                calc
                  R ^ n / R ^ m = R ^ n / R ^ (n + (m - n)):= by simp [yb]
                  _ = R ^ n * ((R ^ (m - n))⁻¹ * (R ^ n)⁻¹):= by
                        simp [pow_add, div_eq_mul_inv, mul_comm]
                  _ = (R ^ (m - n))⁻¹ := by
                        ring_nf
                        simp [b6]
              exact a82.symm
            exact ZS b8 bi
          have: Tendsto (λ R: ℝ ↦ (2: ℝ) ^ m * (R ^ n / R ^ m)) atTop (𝓝 ((2: ℝ) ^ m * 0)) :=
            QP.mul e8
          simpa [bn] using this
        have c1: Tendsto (λ R: ℝ ↦ ((R / 2) ^ m)⁻¹) atTop (𝓝 0):= by
          have a3: Tendsto (λ R: ℝ ↦ R / 2) atTop atTop :=
            (tendsto_id.atTop_div_const (r:= (2: ℝ)) (by norm_num: (0: ℝ) < 2))
          have a6: Tendsto (λ R: ℝ ↦ (R / 2) ^ m) atTop atTop :=
            (Filter.tendsto_pow_atTop (α := ℝ) (n:= m) g1).comp a3
          simpa using! a6.inv_tendsto_atTop
        have a3: Tendsto (λ R: ℝ ↦ (1 + R) / R) atTop (𝓝 (1: ℝ)):= by
          have ym : Tendsto (λ R: ℝ ↦ (R: ℝ)⁻¹) atTop (𝓝 (0: ℝ)):= tendsto_inv_atTop_zero
          have na: Tendsto (λ R: ℝ ↦ (1: ℝ) + (R: ℝ)⁻¹) atTop (𝓝 (1: ℝ)):= by
            simpa using (QP.add ym)
          have b8: (λ R: ℝ ↦ (1 + R) / R) =ᶠ[atTop] λ R: ℝ ↦ (1: ℝ) + (R: ℝ)⁻¹ := by
            filter_upwards [eventually_ne_atTop (0: ℝ)] with R hR
            field_simp [hR]; ring
          exact ZS b8.symm na
        have ms: Tendsto (λ R: ℝ ↦ ((1 + R) / R) ^ n) atTop (𝓝 (1: ℝ)):= by
          simpa using (a3.pow n)
        have w8             :
            Tendsto (λ R: ℝ ↦ (1 + R) ^ n / (R / 2) ^ m) atTop (𝓝 (0: ℝ)):= by
          have b8  :
              (λ   R: ℝ ↦  (1 + R) ^ n / (R / 2) ^ m)
                =ᶠ[atTop] λ R: ℝ ↦ ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m):= by
            filter_upwards [eventually_ne_atTop (0: ℝ)] with R hR
            have zp: (R ^ n: ℝ) ≠ 0:= Zh n hR
            have bn     :
                ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m) = (1 + R) ^ n / (R / 2) ^ m:= by
              calc
                ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m)
                    = ((1 + R) ^ n / R ^ n) * (R ^ n / (R / 2) ^ m):= by
                        simp [div_pow]
                _ = ((1 + R) ^ n * R ^ n) / (R ^ n * (R / 2) ^ m):= by
                        simp [div_mul_div_comm, mul_comm]
                _ = ((1 + R) ^ n * R ^ n) / ((R / 2) ^ m * R ^ n):= by
                        simp [mul_comm]
                _ = (1 + R) ^ n / (R / 2) ^ m:= by
                        simpa [mul_assoc, mul_comm, mul_left_comm] using
                          (mul_div_mul_right (a:= (1 + R) ^ n) (b:= (R / 2) ^ m) zp)
            exact bn.symm
          have a1   :
              Tendsto
                (λ R: ℝ ↦ ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m))
                atTop (𝓝 (0: ℝ)):= by
            simpa [mul_zero] using (ms.mul sl)
          exact ZS b8.symm a1
        have h1: Tendsto (λ R: ℝ ↦ C * ((1 + R) ^ n / (R / 2) ^ m)) atTop (𝓝 0):= by
          simpa using (QP.mul w8)
        have h2: Tendsto (λ R: ℝ ↦ K * ((R / 2) ^ m)⁻¹) atTop (𝓝 0):= by
          simpa using (QP.mul c1)
        have c4   :
            Tendsto
              (λ R: ℝ ↦ C * ((1 + R) ^ n / (R / 2) ^ m) + K * ((R / 2) ^ m)⁻¹)
              atTop (𝓝 0):= by
          simpa using (h1.add h2)
        have kj   :
            (λ   R: ℝ ↦  (C * (1 + R) ^ n + K) / (R / 2) ^ m)
              = λ R: ℝ ↦ C * ((1 + R) ^ n / (R / 2) ^ m) + K * ((R / 2) ^ m)⁻¹ := by
          funext R
          simp [div_eq_mul_inv, mul_add, mul_assoc, mul_comm]
        have e9: Tendsto (λ R: ℝ ↦ (C * (1 + R) ^ n + K) / (R / 2) ^ m) atTop (𝓝 0):= by
          simpa [kj] using c4
        have c3     :
            Tendsto (λ _: ℝ ↦ (m.factorial: ℝ) * (2: ℝ)) atTop
              (𝓝 ((m.factorial: ℝ) * (2: ℝ))):= QP
        have a1:   Tendsto (λ R: ℝ ↦ ((m.factorial: ℝ) * (2: ℝ)) *
              ((C * (1 + R) ^ n + K) / (R / 2) ^ m)) atTop (𝓝 0):= by
          simpa [mul_assoc, mul_left_comm, mul_comm] using (c3.mul e9)
        have qo:      RHS = λ R: ℝ ↦ ((m.factorial: ℝ) * (2: ℝ)) *
              ((C * (1 + R) ^ n + K) / (R / 2) ^ m):= by
          funext R
          dsimp [RHS, K]
          ring_nf
        simpa [qo] using a1
      have j4: ∀ᶠ R in atTop, RHS R < ‖iteratedDeriv m f 0‖ / 2 :=
        (tendsto_order.1 cf).2 _ (half_pos ha)
      have x5: ∀ᶠ R in atTop, ‖iteratedDeriv m f 0‖ ≤ RHS R:= by
        filter_upwards [eventually_gt_atTop (0: ℝ)] with R hRpos
        exact pm R hRpos
      rcases (x5.and j4).exists with ⟨R, a4, c0⟩
      have: ‖iteratedDeriv m f 0‖ < ‖iteratedDeriv m f 0‖ :=
        (Q3 a4 c0).trans (half_lt_self ha)
      exact Wr _ this
    have ex: 0 < m:= Q3 (Zk n) hm
    have g1: m ≠ 0:= QI ex
    have a54: ContDiffAt ℂ (↑m) k (0: ℂ):= (hk.analyticAt 0).contDiffAt
    have a68: ContDiffAt ℂ (↑m) (λ _: ℂ ↦ k 0) (0: ℂ):= contDiffAt_const
    have d2   :
        iteratedDeriv m f 0 =
          iteratedDeriv m k 0 - iteratedDeriv m (λ _: ℂ ↦ k 0) 0:= by
      simpa [f] using! (iteratedDeriv_sub (n:= m) (x:= (0: ℂ)) a54 a68)
    have pz: iteratedDeriv m (λ _: ℂ ↦ k 0) 0 = 0:= by
      simp [iteratedDeriv_const, g1]
    have yv: iteratedDeriv m f 0 = iteratedDeriv m k 0:= by
      simp [d2, pz]
    simpa [yv] using fm
  let P: Polynomial ℂ :=
    ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m ((m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0)
  have zs:    P.natDegree ≤ n:= by
    have a45  :
        P.natDegree ≤
          Finset.fold max 0
            (λ   m: ℕ ↦
              (Polynomial.monomial m ((m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
            (Finset.range (n + 1)):= by
      simpa [P, Function.comp] using
        (Polynomial.natDegree_sum_le (s:= Finset.range (n + 1))
          (f:= λ m: ℕ ↦
            Polynomial.monomial m ((m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0)))
    have yr    :
        Finset.fold max 0
            (λ   m: ℕ ↦
              (Polynomial.monomial m ((m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
            (Finset.range (n + 1)) ≤ n:= by
      refine (Finset.fold_max_le (f:= λ m: ℕ ↦
        (Polynomial.monomial m ((m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
        (b:= 0) (s:= Finset.range (n + 1)) (c:= n)).2 ?_
      refine ⟨Zk n, ?_⟩
      intro m hm
      have bg :
          (Polynomial.monomial m ((m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree ≤ m :=
        Polynomial.natDegree_monomial_le _
      have ya: m ≤ n:= Nat.le_of_lt_succ (Zn.1 hm)
      exact bg.trans ya
    exact a45.trans yr
  have pn:      ∀ z, k z = Polynomial.eval z P:= by
    intro z
    have os:= Complex.taylorSeries_eq_of_entire' (c:= (0: ℂ)) (z:= z) hk
    have eb: ∀ m: ℕ, m ∉ Finset.range (n + 1) →
        ((m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m) = 0:= by
      intro m bk
      have a47: n < m:= by
        have: n + 1 ≤ m:= Nat.le_of_not_lt (by simpa [Zn] using bk)
        exact Nat.lt_of_lt_of_le (Wu n) this
      have hz: iteratedDeriv m k 0 = 0:= j7 m a47
      simp [hz]
    have u6    :
        (∑' m: ℕ, (m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m)
          = ∑ m ∈ Finset.range (n + 1), (m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0 * z ^ m:= by
      simpa [sub_zero] using (tsum_eq_sum (s:= Finset.range (n + 1)) eb)
    have pu      :
        k z = ∑ m ∈ Finset.range (n + 1), (m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0 * z ^ m:= by
      calc
        k z = ∑' m: ℕ, (m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m:= by
          simpa using os.symm
        _ = _:= u6
    have zx    :
        Polynomial.eval z P =
          ∑ m ∈ Finset.range (n + 1), z ^ m * ((m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0):= by
      classical
      change Polynomial.eval₂ (RingHom.id ℂ) z P = _
      let φ : Polynomial ℂ →+* ℂ := Polynomial.eval₂RingHom (RingHom.id ℂ) z
      change φ P = _
      simp [P, φ, Polynomial.eval₂_monomial, mul_comm]
    have mq :
        k z = ∑ m ∈ Finset.range (n + 1), z ^ m * ((m.factorial: ℂ)⁻¹ * iteratedDeriv m k 0):= by
      simpa [mul_comm, mul_left_comm, mul_assoc] using pu
    simpa [zx] using mq
  refine ⟨P, zs, ?_⟩
  intro z
  have: H z = Complex.exp (k z):= by simp [il z]
  simp [this, pn z]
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
private lemma vgj {n: ℕ} (hn: 0 < n) (w: ℂ): ∃ z: ℂ, z ^ n = w:= by
  classical
  by_cases hw: w = 0
  · subst hw
    refine ⟨0, ?_⟩
    have b6: n ≠ 0:= XN hn
    simp [b6]
  · refine ⟨Complex.exp (Complex.log w / n), ?_⟩
    have b6: (n: ℂ) ≠ 0:= by
      exact_mod_cast (XN hn)
    calc
      (Complex.exp (Complex.log w / n)) ^ n
          = Complex.exp ((n: ℂ) * (Complex.log w / n)):= by
              simpa using (Complex.exp_nat_mul (Complex.log w / n) n).symm
      _ = Complex.exp (Complex.log w):= by
            have: (n: ℂ) * (Complex.log w / n) = Complex.log w:= by
              field_simp [b6]
            simp [this]
      _ = w:= by simpa using (Complex.exp_log hw)
private lemma vhr (a: ℂ) (ha: a ≠ 0) :
    a * ((starRingEnd ℂ) a / (‖a‖ : ℂ)) = (‖a‖ : ℂ):= by
  have p0: 0 < ‖a‖ := Qj.mpr ha
  have mb: (‖a‖ : ℂ) ≠ 0:= by
    exact_mod_cast (QI p0)
  have a1: a * (starRingEnd ℂ) a = (Complex.normSq a: ℂ) :=
    Complex.mul_conj a
  have b5: (Complex.normSq a: ℂ) = ((‖a‖ ^ 2: ℝ): ℂ):= by
    exact_mod_cast (Complex.normSq_eq_norm_sq a)
  have a3:   ((‖a‖ ^ 2: ℝ): ℂ) / (‖a‖ : ℂ) = (‖a‖ : ℂ):= by
    have: ((‖a‖ ^ 2: ℝ): ℂ) = (‖a‖ : ℂ) * (‖a‖ : ℂ):= by
      simp [Xi]
    calc
      ((‖a‖ ^ 2: ℝ): ℂ) / (‖a‖ : ℂ)
          = ((‖a‖ : ℂ) * (‖a‖ : ℂ)) / (‖a‖ : ℂ):= by simp [this]
      _ = (‖a‖ : ℂ):= by
            field_simp [mb]
  calc
    a * ((starRingEnd ℂ) a / (‖a‖ : ℂ))
        = (a * (starRingEnd ℂ) a) / (‖a‖ : ℂ):= by
            simp [div_eq_mul_inv, mul_assoc]
    _ = (Complex.normSq a: ℂ) / (‖a‖ : ℂ):= by simp [a1]
    _ = ((‖a‖ ^ 2: ℝ): ℂ) / (‖a‖ : ℂ):= by simp [b5]
    _ = (‖a‖ : ℂ):= a3
private lemma vfe
    (P: Polynomial ℂ) (hn: 0 < P.natDegree) :
    ∃ R0: ℝ, 0 < R0 ∧
      ∀ R: ℝ, R0 ≤ R →
        ∃ z: ℂ, ‖z‖ = R ∧
          (‖P.leadingCoeff‖ / 2) * R ^ P.natDegree ≤ (P.eval z).re:= by
  classical
  set n: ℕ := P.natDegree
  have b6: 0 < n:= hn
  have ds: P ≠ 0:= by
    intro h0
    simp [n, h0] at b6
  have hLC: P.leadingCoeff ≠ 0:= Polynomial.leadingCoeff_ne_zero.mpr ds
  set a: ℂ := P.leadingCoeff
  have ha: a ≠ 0:= hLC
  have r7: 0 < ‖a‖ := Qj.mpr ha
  set wtarget: ℂ := (starRingEnd ℂ) a / (‖a‖ : ℂ)
  have z5:            ‖wtarget‖ = (1: ℝ):= by
    calc
      ‖wtarget‖ = ‖(starRingEnd ℂ) a‖ / ‖(‖a‖ : ℂ)‖ := by
        simp [wtarget]
      _ = ‖a‖ / ‖a‖ := by simp
      _ = (1: ℝ):= by
        field_simp [r7.ne']
  rcases vgj (n:= n) b6 (w:= wtarget) with ⟨w, hw⟩
  have oo: ‖w‖ = (1: ℝ):= by
    have a6: (‖w‖ : ℝ) ^ n = 1:= by
      have:= congrArg (λ z: ℂ ↦ ‖z‖) hw
      simpa [norm_pow, z5] using this
    have a46 : n ≠ 0:= XN b6
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) a46).1 a6
  set S: ℝ := ∑ i ∈ Finset.range n, ‖P.coeff i‖
  set R0: ℝ := max 1 (2 * S / ‖a‖)
  refine ⟨R0, ?_, ?_⟩
  · have: (0: ℝ) < (1: ℝ):= by norm_num
    exact Qf this (Qh _ _)
  · intro R hR
    have q2: (1: ℝ) ≤ R:= by
      exact Qc (Qh _ _) hR
    have z3: 0 ≤ R:= Qc (by norm_num) q2
    set z: ℂ := (R: ℂ) * w
    have g9: ‖z‖ = R:= by
      have: ‖z‖ = |R| * ‖w‖ := by
        simp [z]
      simp [this, oo, Q5 z3]
    have vg:     P.eval z =
        (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + P.coeff n * z ^ n:= by
      have c4: P.eval z = ∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i:= by
        have: P.natDegree + 1 = n + 1:= by simp [n]
        simpa [this] using (Polynomial.eval_eq_sum_range (p:= P) z)
      have d7     :
          (∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i)
            = (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + P.coeff n * z ^ n:= by
        simpa using (QB (f:= λ i ↦ P.coeff i * z ^ i) n)
      exact c4.trans d7
    have ca           :
        ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ S * R ^ (n - 1):= by
      have h1 :
          ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ := by
        simpa using (XS (Finset.range n) (λ i ↦ P.coeff i * z ^ i))
      have e7:    ∀ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ ≤ ‖P.coeff i‖ * R ^ (n - 1):= by
        intro i hi
        have yn: i < n:= Zn.mp hi
        have yo: i ≤ n - 1:= Nat.le_pred_of_lt yn
        have i9: ‖z‖ ^ i ≤ R ^ (n - 1):= by
          have ey: ‖z‖ ^ i ≤ ‖z‖ ^ (n - 1) :=
            pow_le_pow_right₀ (by simpa [g9] using q2) yo
          simpa [g9] using ey
        calc
          ‖P.coeff i * z ^ i‖ = ‖P.coeff i‖ * ‖z‖ ^ i:= by
            simp [norm_pow]
          _ ≤ ‖P.coeff i‖ * R ^ (n - 1):= by
            exact Qa i9 (norm_nonneg _)
      have h2 :
          ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1):= by
        exact Qt (λ i hi ↦ e7 i hi)
      have h3 :
          (∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1))
            = (∑ i ∈ Finset.range n, ‖P.coeff i‖) * R ^ (n - 1):= by
        simp [Wd]
      have c8: (∑ i ∈ Finset.range n, ‖P.coeff i‖) ≤ S:= by
        simp [S]
      calc
        ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ := h1
        _ ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1):= h2
        _ = (∑ i ∈ Finset.range n, ‖P.coeff i‖) * R ^ (n - 1):= h3
        _ ≤ S * R ^ (n - 1):= by
              exact Qb c8 (QQ z3 _)
    have jl:        (P.coeff n * z ^ n).re = ‖a‖ * R ^ n:= by
      have rr: w ^ n = wtarget:= hw
      have vf: a * w ^ n = (‖a‖ : ℂ):= by
        have: a * w ^ n = a * wtarget:= by simp [rr]
        simpa [wtarget, a] using (this.trans (vhr a ha))
      have m2: z ^ n = ((R: ℂ) ^ n) * (w ^ n):= by
        simp [z, mul_pow, mul_comm]
      have qa: P.coeff n = a:= by simp [a, n, Polynomial.coeff_natDegree]
      have a35:  ∀ m: ℕ, (((R: ℂ) ^ m).re) = R ^ m:= by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            simp [pow_succ, ih, mul_re]
      calc
        (P.coeff n * z ^ n).re
            = (a * z ^ n).re:= by simp [qa]
        _ = (a * (((R: ℂ) ^ n) * (w ^ n))).re:= by simp [m2]
        _ = (((R: ℂ) ^ n) * (a * (w ^ n))).re:= by
              ring_nf
        _ = (((R: ℂ) ^ n) * (‖a‖ : ℂ)).re:= by simp [vf]
        _ = (((R: ℂ) ^ n).re) * ‖a‖ := by
              simp [mul_re]
        _ = (R ^ n) * ‖a‖ := by simp [a35 n]
        _ = ‖a‖ * R ^ n:= by ring
    refine ⟨z, g9, ?_⟩
    have gu:        (∑ i ∈ Finset.range n, P.coeff i * z ^ i).re
        ≥ -‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ := by
      have h9: |(∑ i ∈ Finset.range n, P.coeff i * z ^ i).re|
          ≤ ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ :=
        Zm _
      have:= Wq h9
      simpa using this
    have kl       :
        (P.eval z).re ≥ (P.coeff n * z ^ n).re - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ := by
      have: (P.eval z).re =
          (∑ i ∈ Finset.range n, P.coeff i * z ^ i).re + (P.coeff n * z ^ n).re:= by
        simp [vg, add_comm]
      linarith [this, gu]
    have u0: R0 ≤ R:= hR
    have zq: 2 * S / ‖a‖ ≤ R:= Qc (Qo _ _) u0
    have hRpos: 0 < R:= Qf (by norm_num: (0: ℝ) < 1) q2
    have fy : 0 ≤ R:= Qg hRpos
    have sy: 1 ≤ n:= Nat.succ_le_of_lt b6
    have ij:        S * R ^ (n - 1) ≤ (‖a‖ / 2) * R ^ n:= by
      have p8: 0 < ‖a‖ := r7
      have fv: S ≤ (‖a‖ / 2) * R:= by
        have: 2 * S ≤ ‖a‖ * R:= by
          have:= (Qa zq (by linarith [p8.le] : (0: ℝ) ≤ ‖a‖))
          have d5: (‖a‖ : ℝ) ≠ 0:= QI p8
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, d5] using this
        have: S ≤ (‖a‖ * R) / 2:= by linarith
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have: S * R ^ (n - 1) ≤ (‖a‖ / 2) * R * R ^ (n - 1):= by
        have cr: 0 ≤ R ^ (n - 1):= QQ fy _
        exact Qb fv cr
      have hRR: R * R ^ (n - 1) = R ^ n:= by
        have: n = (n - 1) + 1:= by
          exact (Wh sy).symm
        rw [this, pow_succ]
        ring_nf; grind
      simpa [mul_assoc, hRR] using this
    have iu        :
        (‖a‖ / 2) * R ^ n ≤ (P.eval z).re:= by
      have pl : ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ (‖a‖ / 2) * R ^ n:= by
        exact ca.trans ij
      have yh: (P.coeff n * z ^ n).re = ‖a‖ * R ^ n:= by simpa [a] using jl
      have gt :
          (‖a‖ * R ^ n) - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ (P.eval z).re:= by
        simpa [yh] using kl
      have d2   :
          (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n ≤
            (‖a‖ * R ^ n) - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ :=
        sub_le_sub_left pl (‖a‖ * R ^ n)
      have a29: (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n = (‖a‖ / 2) * R ^ n:= by ring
      have: (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n ≤ (P.eval z).re :=
        d2.trans gt
      simpa [a29] using this
    simpa [a, n] using iu
theorem vdD
    {ρ : ℝ} (hρ : 0 ≤ ρ) (P: Polynomial ℂ)
    (b7      :
      ∃ C > 0, ∀ z: ℂ,
        Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    P.natDegree ≤ Nat.floor ρ := by
  classical
  by_cases t4: P.natDegree = 0
  · simp [t4]
  · have xs:    0 < P.natDegree:= Zp t4
    rcases vfe (P:= P) xs with ⟨R0, b53, a36⟩
    rcases b7 with ⟨C, d4, hC⟩
    have vn: 0 < ‖P.leadingCoeff‖ := by
      have ds: P ≠ 0:= by
        intro h0
        simp [h0] at t4
      have: P.leadingCoeff ≠ 0:= (Polynomial.leadingCoeff_ne_zero).2 ds
      exact Qj.2 this
    let c: ℝ := ‖P.leadingCoeff‖ / 2
    have zh: 0 < c:= by
      have: (0: ℝ) < (2: ℝ):= by norm_num
      exact (div_pos vn this)
    have ev:         (P.natDegree: ℝ) ≤ ρ := by
      by_contra a42
      have xw : ρ < (P.natDegree: ℝ):= QU a42
      let δ : ℝ := (P.natDegree: ℝ) - ρ
      have hδ : 0 < δ := XE.2 xw
      let K0: ℝ := (C * (2: ℝ) ^ ρ) / c
      have hK0: ∃ R1, ∀ R ≥ R1, K0 + 1 ≤ R ^ δ := by
        have h: ∀ᶠ R in (atTop: Filter ℝ), K0 + 1 ≤ R ^ δ :=
          (tendsto_atTop.mp (tendsto_rpow_atTop hδ)) (K0 + 1)
        rcases (eventually_atTop.1 h) with ⟨R1, vl⟩
        exact ⟨R1, vl⟩
      rcases hK0 with ⟨R1, vl⟩
      set R: ℝ := max (max R0 1) R1
      have u0: R0 ≤ R:= Qc (Qh _ _) (Qh _ _)
      have q2: (1: ℝ) ≤ R:= Qc (Qo _ _) (Qh _ _)
      have nf: R1 ≤ R:= Qo _ _
      have v8: 0 < R:= Qf (by norm_num: (0: ℝ) < 1) q2
      have hRδ : K0 + 1 ≤ R ^ δ := vl R nf
      rcases a36 R u0 with ⟨z, g9, wo⟩
      have fd         :
          (P.eval z).re ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖):= by
        have a0: 0 < ‖Complex.exp (Polynomial.eval z P)‖ := by
          simp
        have a4  :
            ‖Complex.exp (Polynomial.eval z P)‖ ≤
              1 + ‖Complex.exp (Polynomial.eval z P)‖ := by
          linarith [norm_nonneg (Complex.exp (Polynomial.eval z P))]
        have m7: Real.log ‖Complex.exp (Polynomial.eval z P)‖
            ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) :=
          Qk a0 a4
        have x3: Real.log ‖Complex.exp (Polynomial.eval z P)‖ = (P.eval z).re:= by
          simp [Complex.norm_exp]
        simpa [x3] using m7
      have fc :
          Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ ρ :=
        hC z
      have e8: c * R ^ (P.natDegree: ℝ) ≤ C * (1 + R) ^ ρ := by
        have rj : c * R ^ P.natDegree ≤ (P.eval z).re:= by
          simpa [c] using wo
        have oj : c * R ^ (P.natDegree: ℝ) ≤ (P.eval z).re:= by
          simpa [Real.rpow_natCast, c] using rj
        have: c * R ^ (P.natDegree: ℝ) ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) :=
          oj.trans fd
        have: c * R ^ (P.natDegree: ℝ) ≤ C * (1 + ‖z‖) ^ ρ :=
          this.trans fc
        simpa [g9] using this
      have wf: (1 + R: ℝ) ≤ R * 2:= by linarith
      have xj: (1 + R: ℝ) ^ ρ ≤ (R * 2) ^ ρ :=
        Q7 (by linarith [v8.le]) wf hρ
      have hR2: (R * 2) ^ ρ = R ^ ρ * (2: ℝ) ^ ρ := by
        have t9: 0 ≤ R:= Qg v8
        have i0: 0 ≤ (2: ℝ):= by norm_num
        simpa [mul_assoc] using (QM t9 i0 (z:= ρ))
      have bi : c * R ^ (P.natDegree: ℝ) ≤ C * (R ^ ρ * (2: ℝ) ^ ρ):= by
        have:= Qc e8 (Qa xj (Qg d4))
        simpa [hR2, mul_assoc, mul_left_comm, mul_comm] using this
      have dq: 0 < R ^ ρ := Qv v8 _
      have vj: (R ^ ρ : ℝ) ≠ 0:= QI dq
      have a3   :
          (c * R ^ (P.natDegree: ℝ)) / (R ^ ρ) ≤ C * (2: ℝ) ^ ρ := by
        have h :=
            Qp bi (Qg dq)
        have a76: (C * (R ^ ρ * (2: ℝ) ^ ρ)) / (R ^ ρ) = C * (2: ℝ) ^ ρ := by
          field_simp [vj]
        simpa [a76, mul_assoc, mul_left_comm, mul_comm] using h
      have zo: R ^ δ = R ^ (P.natDegree: ℝ) / R ^ ρ := by
        simpa [δ] using (Real.rpow_sub v8 (P.natDegree: ℝ) ρ)
      have vk: c * (R ^ δ) ≤ C * (2: ℝ) ^ ρ := by
        have a78: c * (R ^ δ) = (c * R ^ (P.natDegree: ℝ)) / (R ^ ρ):= by
          simp [zo, div_eq_mul_inv, mul_left_comm, mul_comm]
        simpa [a78] using a3
      have qm : R ^ δ ≤ K0:= by
        have: R ^ δ ≤ (C * (2: ℝ) ^ ρ) / c:= by
          refine (le_div_iff₀ zh).2 ?_
          simpa [mul_assoc, mul_left_comm, mul_comm] using vk
        simpa [K0] using this
      have: K0 + 1 ≤ K0:= Qc hRδ (Qc qm (le_rfl))
      exact (XF this) (lt_add_of_pos_right _ (by norm_num: (0: ℝ) < 1))
    exact (Xq hρ).2 ev
theorem vcU {τ : ℝ} (hτ : 0 ≤ τ) (P: Polynomial ℂ)
    (d8     :
      ∃ C > 0, ∀ z: ℂ,
        ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)) :
    P.natDegree ≤ Nat.floor τ := by
  rcases d8 with ⟨C, d4, hC⟩
  have cs          :
      ∃ C > 0, ∀ z: ℂ,
        Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ τ :=
    Real.vca
      (f:= λ z: ℂ ↦ Complex.exp (Polynomial.eval z P))
      (r:= λ z: ℂ ↦ 1 + ‖z‖) d4 hτ
      (λ z ↦ by linarith [norm_nonneg z]) hC
  exact vdD (ρ := τ) hτ P cs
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
    {f: ℂ → ℂ} (c5: Differentiable ℂ f) (hnot: ∃ z: ℂ, f z ≠ 0)
    {B r: ℝ} (hrpos: 0 < r) (oz: r ≤ B)
    (smallSet: Set (vab f (Set.univ: Set ℂ))) (hsmall_fin: smallSet.Finite)
    (hsmallSet :
      smallSet = {p: vab f (Set.univ: Set ℂ) | ‖vaa p‖ ≤ B})
    (b9         :
      let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
      let a: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
      r ∉ small.image a) :
    ∀ u: ℂ, ‖u‖ = r → f u ≠ 0:= by
  classical
  let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
  let a: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  let bad: Finset ℝ := small.image a
  have i1 : r ∉ bad:= by
    simpa [bad, small, a] using b9
  have ax     :
      ∀ p: vab f (Set.univ: Set ℂ),
        ‖vaa p‖ ≤ B → r ≠ ‖vaa p‖ := by
    intro p st b8
    have kw: p ∈ small:= by
      have bc: p ∈ smallSet:= by
        simpa [hsmallSet] using st
      simpa [small] using (hsmall_fin.mem_toFinset.2 bc)
    have: r ∈ bad:= Wy.2 ⟨p, kw, by simpa [a] using b8.symm⟩
    exact (i1 this).elim
  exact vdk (f:= f) c5 hnot
    (B:= B) (r:= r) hrpos oz ax
theorem vbW
    {f: ℂ → ℂ} {ρ τ : ℝ} {m: ℕ}
    (bf : (m: ℝ) ≤ ρ) (hτ : ρ < τ) (f6: τ < (m + 1: ℝ))
    (hτ_nonneg: 0 ≤ τ)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (hsumτ : Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ τ)) :
    let Sτ : ℝ :=
      ∑' p: vab f (Set.univ: Set ℂ), ‖vaa p‖⁻¹ ^ τ
    let Cprod: ℝ := vaS m τ Sτ
    ∀ {R r: ℝ}, 0 < R → 1 ≤ R → R ≤ r → r ≤ 2 * R →
      ∀ (smallSet: Set (vab f (Set.univ: Set ℂ)))
        (hsmall_fin: smallSet.Finite),
        smallSet =
            {p: vab f (Set.univ: Set ℂ) |
              ‖vaa p‖ ≤ 4 * R} →
        (let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
         let a: vab f (Set.univ: Set ℂ) → ℝ :=
          λ p ↦ ‖vaa p‖
         r ∉ small.image a) →
        (let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
         let a: vab f (Set.univ: Set ℂ) → ℝ :=
          λ p ↦ ‖vaa p‖
         (∑ p ∈ small, (1: ℝ) * CartanBound.φ (r / a p)) ≤
          CartanBound.Cφ * (small.card: ℝ)) →
        ∀ u: ℂ, ‖u‖ = r →
          ‖(u ^ analyticOrderNatAt f 0 *
              vac m f (Set.univ: Set ℂ) u)⁻¹‖
            ≤ Real.exp (Cprod * (1 + r) ^ τ):= by
  classical
  intro Sτ Cprod R r hRpos ce hR_le_r f8 smallSet hsmall_fin
    hsmallSet b9 hr_phi u hur
  let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
  let a: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  let bad: Finset ℝ := small.image a
  have i1 : r ∉ bad:= by
    simpa [bad, small, a] using b9
  have hr1: (1: ℝ) ≤ r:= Qc ce hR_le_r
  have ba: ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ ≤ 1 :=
    Complex.vee u (analyticOrderNatAt f 0) (by simpa [hur] using hr1)
  let fac: vab f (Set.univ: Set ℂ) → ℂ :=
    λ p ↦ vae m (u / vaa p)
  have h7   :
      HasProdLocallyUniformlyOn
        (λ   (p: vab f (Set.univ: Set ℂ)) (w: ℂ) ↦
          vae m (w / vaa p))
        (vac m f (Set.univ: Set ℂ))
        (Set.univ: Set ℂ) :=
    vav (m:= m) (f:= f) h_sum
  have d3 :
      HasProd fac (vac m f (Set.univ: Set ℂ) u) :=
    h7.hasProd (by simp: u ∈ (Set.univ: Set ℂ))
  let ap: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  have: DecidablePred (λ p: vab f (Set.univ: Set ℂ) ↦ p ∈ small) :=
    Classical.decPred _
  let b: vab f (Set.univ: Set ℂ) → ℝ :=
    λ   p ↦
      if hp: p ∈ small then
        CartanBound.φ (r / ap p) + (m: ℝ) * (1 + (r / ap p) ^ τ)
      else
        (2: ℝ) * (r / ap p) ^ τ
  have e7:    ∀ p, ‖(fac p)⁻¹‖ ≤ Real.exp (b p):= by
    intro p
    by_cases hp: p ∈ small
    · have oq:      r ≠ ap p:= by
        intro b8
        have: r ∈ bad:= by
          refine Wy.2 ⟨p, hp, ?_⟩
          simp [ap, a, b8]
        exact (i1 this).elim
      have wu: vaa p ≠ 0:= vao p
      have ig : (m: ℝ) ≤ τ := Qc bf (Qg hτ)
      have xy    :
          ‖(vae m (u / vaa p))⁻¹‖
            ≤ Real.exp (CartanBound.φ (r / ap p) + (m: ℝ) * (1 + (r / ap p) ^ τ)):= by
        simpa [ap] using
          (vdt (m:= m) (τ := τ) (r:= r)
              (u:= u) (a:= vaa p)
              (hur:= hur) (ha:= wu) (hr:= by simpa [ap] using oq) ig)
      simpa [fac, b, hp] using xy
    · have ti:     (4 * R: ℝ) < ap p:= by
        have: ¬ap p ≤ 4 * R:= by
          intro a4
          have: p ∈ small:= by
            have bc: p ∈ smallSet:= by
              simpa [hsmallSet, ap] using a4
            simpa [small] using (hsmall_fin.mem_toFinset.2 bc)
          exact hp this
        exact QU this
      have m3 : ‖u / vaa p‖ ≤ (1 / 2: ℝ) :=
        vbu (z:= u) (a:= vaa p)
          (R:= 2 * R) (by nlinarith [hRpos]) (by rw [hur]; exact f8)
          (by nlinarith [ti])
      have dv: τ ≤ (m + 1: ℝ):= Qg f6
      have a60  :
          ‖(vae m (u / vaa p))⁻¹‖ ≤
            Real.exp ((2: ℝ) * (r / ap p) ^ τ):= by
        simpa [ap] using
          (vdC (m:= m) (τ := τ) (r:= r)
              (u:= u) (a:= vaa p)
              (hur:= hur) (ha:= vao p) (hz:= m3) dv)
      simpa [fac, b, hp] using a60
  have zl    :
      ∀ s: Finset (vab f (Set.univ: Set ℂ)),
        (∑ p ∈ s, b p) ≤ Cprod * (1 + r) ^ τ := by
    intro s
    simpa [small, ap, b, Sτ, Cprod, a, hsmallSet] using
      (Complex.Hadamard.vgb (f:= f) (m:= m) (τ := τ) (R:= R) (r:= r)
        (hRpos:= hRpos) (hrpos:= Qf hRpos hR_le_r)
        (hR_le_r:= hR_le_r) (hτ_nonneg:= hτ_nonneg)
        (smallSet:= smallSet) (hsmall_fin:= hsmall_fin) (hsmallSet:= hsmallSet)
        (hsumτ := hsumτ)
        (hr_phi:= by
          simpa [small, a, one_mul] using hr_phi)
        s)
  have fq         :
      ‖(vac m f (Set.univ: Set ℂ) u)⁻¹‖ ≤
        Real.exp (Cprod * (1 + r) ^ τ):= by
    refine vcI
      (α := vab f (Set.univ: Set ℂ)) (fac:= fac)
      (F:= vac m f (Set.univ: Set ℂ) u)
      d3 (b:= b) (B:= Cprod * (1 + r) ^ τ) ?_ ?_
    · exact e7
    · intro s
      exact zl s
  have a1   :
      ‖(u ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ: Set ℂ) u)⁻¹‖
        =
      ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ *
        ‖(vac m f (Set.univ: Set ℂ) u)⁻¹‖ := by
    simp [mul_inv_rev, mul_comm]
  rw [a1]
  have :
      ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ *
          ‖(vac m f (Set.univ: Set ℂ) u)⁻¹‖
        ≤ 1 * Real.exp (Cprod * (1 + r) ^ τ) :=
    Qw ba fq (by positivity) (by positivity)
  simpa using this
theorem vcA
    {f H: ℂ → ℂ} {ρ τ : ℝ} {m: ℕ} {Cf: ℝ}
    (bf : (m: ℝ) ≤ ρ) (hτ : ρ < τ) (f6: τ < (m + 1: ℝ))
    (hτ_nonneg: 0 ≤ τ) (c5: Differentiable ℂ f)
    (hnot: ∃ z: ℂ, f z ≠ 0)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (hsumτ : Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ τ))
    (p1 : ∀ z: ℂ, ‖f z‖ ≤ Real.exp (Cf * (1 + ‖z‖) ^ τ))
    (j2:      ∀ z: ℂ,
      f z =
        H z * z ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ: Set ℂ) z) :
    let Sτ : ℝ :=
      ∑' p: vab f (Set.univ: Set ℂ), ‖vaa p‖⁻¹ ^ τ
    let Cprod: ℝ := vaS m τ Sτ
    ∀ {R r: ℝ}, 0 < R → 1 ≤ R → R ≤ r → r ≤ 2 * R → 0 < r →
      ∀ (smallSet: Set (vab f (Set.univ: Set ℂ)))
        (hsmall_fin: smallSet.Finite),
        smallSet =
            {p: vab f (Set.univ: Set ℂ) |
              ‖vaa p‖ ≤ 4 * R} →
        (let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
         let a: vab f (Set.univ: Set ℂ) → ℝ :=
          λ p ↦ ‖vaa p‖
         r ∉ small.image a) →
        (let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
         let a: vab f (Set.univ: Set ℂ) → ℝ :=
          λ p ↦ ‖vaa p‖
         (∑ p ∈ small, (1: ℝ) * CartanBound.φ (r / a p)) ≤
          CartanBound.Cφ * (small.card: ℝ)) →
        ∀ u: ℂ, ‖u‖ = r → ‖H u‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ):= by
  classical
  intro Sτ Cprod R r hRpos ce hR_le_r f8 hrpos smallSet hsmall_fin
    hsmallSet b9 hr_phi u hur
  let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
  let a: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  let bad: Finset ℝ := small.image a
  have i1 : r ∉ bad:= by
    simpa [bad, small, a] using b9
  have dn      :
      f u =
        H u * (u ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ: Set ℂ) u):= by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (j2 u)
  have tx: f u ≠ 0:= by
    have km: r ≤ 4 * R:= by nlinarith [f8, hRpos]
    exact vdF (f:= f) c5 hnot
      (B:= 4 * R) (r:= r) hrpos km smallSet hsmall_fin hsmallSet
      (by simpa [small, a] using b9) u hur
  have y0      :
      (u ^ analyticOrderNatAt f 0 *
        vac m f (Set.univ: Set ℂ) u) ≠ 0:= by
    intro zf
    have: f u = 0:= by simpa [zf] using dn
    exact tx this
  have hHu :
      H u =
        f u / (u ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ: Set ℂ) u):= by
    exact eq_div_of_mul_eq y0 (Eq.symm dn)
  have a61: ‖f u‖ ≤ Real.exp (Cf * (1 + r) ^ τ):= by
    simpa [hur] using p1 u
  have mu       :
      ‖(u ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ: Set ℂ) u)⁻¹‖
        ≤ Real.exp (Cprod * (1 + r) ^ τ):= by
    simpa [Sτ, Cprod] using
      (vbW
        (f:= f) (ρ := ρ) (τ := τ) (m:= m)
        bf hτ f6 hτ_nonneg h_sum hsumτ
        (R:= R) (r:= r) hRpos ce hR_le_r f8
        smallSet hsmall_fin hsmallSet
        (by simpa [small, a] using b9)
        (by simpa [small, a, one_mul] using hr_phi)
        u hur)
  have :
      ‖H u‖ ≤
        ‖f u‖ *
          ‖(u ^ analyticOrderNatAt f 0 *
            vac m f (Set.univ: Set ℂ) u)⁻¹‖ := by
    have :
        ‖H u‖ =
          ‖f u /
            (u ^ analyticOrderNatAt f 0 *
              vac m f (Set.univ: Set ℂ) u)‖ := by
      simp [hHu]
    simp [div_eq_mul_inv, norm_inv, this]
  have a1   :
      ‖f u‖ *
          ‖(u ^ analyticOrderNatAt f 0 *
            vac m f (Set.univ: Set ℂ) u)⁻¹‖
        ≤ Real.exp (Cf * (1 + r) ^ τ) * Real.exp (Cprod * (1 + r) ^ τ) :=
    Qw a61 mu (by positivity) (by positivity)
  have t1   :
      Real.exp (Cf * (1 + r) ^ τ) * Real.exp (Cprod * (1 + r) ^ τ)
        = Real.exp ((Cf + Cprod) * (1 + r) ^ τ):= by
    simp [Real.exp_add, add_mul, add_comm]
  have: ‖H u‖ ≤ Real.exp ((Cf + Cprod) * (1 + r) ^ τ) :=
    (this.trans a1).trans_eq t1
  have sj     :
      Real.exp ((Cf + Cprod) * (1 + r) ^ τ) ≤
        Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ):= by
    refine Qq.2 ?_
    have y7: 0 ≤ (1 + r) ^ τ := by positivity
    nlinarith
  exact this.trans sj
theorem vcL {f H: ℂ → ℂ} {ρ τ : ℝ} {m: ℕ}
    (hρ : 0 ≤ ρ) (bf : (m: ℝ) ≤ ρ) (hτ : ρ < τ) (f6: τ < (m + 1: ℝ))
    (hτ_nonneg: 0 ≤ τ) (c5: Differentiable ℂ f) (d1: Differentiable ℂ H)
    (hnot: ∃ z: ℂ, f z ≠ 0)
    (h_sum: Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (m + 1)))
    (b7: ∃ C > 0, ∀ z: ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    (j2:      ∀ z: ℂ,
      f z =
        H z * z ^ analyticOrderNatAt f 0 *
          vac m f (Set.univ: Set ℂ) z) :
    ∃ C > 0, ∀ z: ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ):= by
  rcases b7 with ⟨Cf, w1, hCf⟩
  have hsumτ :
      Summable (λ p: vab f (Set.univ: Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ τ) :=
    vaE (f:= f) (ρ := ρ) (τ := τ)
      hρ hτ c5 hnot ⟨Cf, w1, hCf⟩
  let Sτ : ℝ := ∑' p: vab f (Set.univ: Set ℂ), ‖vaa p‖⁻¹ ^ τ
  have g8: 0 ≤ Sτ := Zb λ _ ↦
    Ql (QH.2 (norm_nonneg _)) _
  let Cprod: ℝ := vaS m τ Sτ
  have o3: 0 ≤ Cprod:= by
    simpa [Cprod] using veP (m:= m) (τ := τ) g8
  have p1 : ∀ z: ℂ, ‖f z‖ ≤ Real.exp (Cf * (1 + ‖z‖) ^ τ) :=
    Real.ved
      (f:= f) (r:= λ z: ℂ ↦ 1 + ‖z‖) (C:= Cf) (ρ := ρ) (τ := τ)
      w1.le (λ z ↦ by linarith [norm_nonneg z]) (Qg hτ) hCf
  refine ⟨(Cf + Cprod + 10) * (3: ℝ) ^ τ, by
    have h3τ : 0 < (3: ℝ) ^ τ := by positivity
    nlinarith [w1, o3, h3τ], ?_⟩
  intro z
  let R: ℝ := max ‖z‖ 1
  have hRpos: 0 < R:= Qf (by norm_num) (Qo _ _)
  have ce: (1: ℝ) ≤ R:= Qo _ _
  let smallSet: Set (vab f (Set.univ: Set ℂ)) :=
    {p | ‖vaa p‖ ≤ 4 * R}
  have hsmall_fin: smallSet.Finite:= by
    have: Metric.closedBall (0: ℂ) (4 * R) ⊆ (Set.univ: Set ℂ):= by simp
    simpa [smallSet] using
      (vat (f:= f) (U:= (Set.univ: Set ℂ))
        (B:= 4 * R) this)
  let small: Finset (vab f (Set.univ: Set ℂ)):= hsmall_fin.toFinset
  let a: vab f (Set.univ: Set ℂ) → ℝ := λ p ↦ ‖vaa p‖
  have p8: ∀ p ∈ small, 0 < a p:= by
    intro p hp
    exact Qj.2 (vao p)
  let bad: Finset ℝ := small.image a
  rcases CartanBound.vbL
      (s:= small) (w:= λ _ ↦ (1: ℝ)) (a:= a)
      (hw:= by intro _ _; norm_num) (ha:= p8) (bad:= bad) (R:= R) hRpos with
    ⟨r, ay, b9, hr_phi⟩
  have hR_le_r: R ≤ r:= Qg ay.1
  have f8: r ≤ 2 * R:= ay.2
  have hrpos: 0 < r:= Qf hRpos hR_le_r
  have qb      :
      ∀ u: ℂ, ‖u‖ = r → ‖H u‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ):= by
    simpa [Sτ, Cprod] using
      (vcA
        (f:= f) (H:= H) (ρ := ρ) (τ := τ) (m:= m) (Cf:= Cf)
        bf hτ f6 hτ_nonneg c5 hnot h_sum hsumτ p1 j2
        (R:= R) (r:= r) hRpos ce hR_le_r f8 hrpos
        smallSet hsmall_fin (by rfl)
        (by simpa [small, a, bad] using b9)
        (by simpa [small, a, one_mul, Finset.sum_const, nsmul_eq_mul] using hr_phi))
  have c7: z ∈ Metric.ball (0: ℂ) r:= by
    rw [QT, dist_zero_right]
    exact Q3 (Qh _ _) ay.1
  have j1 :
      ‖H z‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ):= by
    exact Complex.vcE d1 hrpos c7 qb
  have pa: 1 + r ≤ 3 * (1 + ‖z‖):= by
    exact Real.vcx (norm_nonneg z)
      (by simpa [R] using f8)
  have e8    :
      Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ)
        ≤ Real.exp (((Cf + Cprod + 10) * (3: ℝ) ^ τ) * (1 + ‖z‖) ^ τ):= by
    have y7: 0 ≤ (Cf + Cprod + 10):= by nlinarith [Qg w1, o3]
    exact Real.vdw y7 (by norm_num)
      (by linarith [Qg hrpos]) (by positivity) hτ_nonneg pa
  simpa [mul_assoc] using j1.trans e8
theorem vem {f: ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (c5: Differentiable ℂ f)
    (hnot: ∃ z: ℂ, f z ≠ 0)
    (b7: ∃ C > 0, ∀ z: ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    ∃ (P: Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z: ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            vac (Nat.floor ρ) f (Set.univ: Set ℂ) z:= by
  set m: ℕ := Nat.floor ρ
  have h_sum :
      Summable (λ p: vab f (Set.univ: Set ℂ) ↦
        ‖vaa p‖⁻¹ ^ (m + 1)):= by
    simpa [m] using
      (vaZ (f:= f) (ρ := ρ)
        hρ c5 hnot b7)
  rcases vdu (m:= m) (f:= f) c5 hnot h_sum with
    ⟨H, d1, ga, j2⟩
  rcases Real.vaG hρ with
    ⟨τ, hτ, f6, hτ_nonneg, s9⟩
  have g2 : Nat.floor τ = m:= by
    simpa [m] using s9
  have oi: τ < (m + 1: ℝ):= by
    simpa [m] using f6
  have gb: τ < ((m + 1: ℕ): ℝ):= by
    simpa [Nat.cast_add, Nat.cast_one] using oi
  have bf : (m: ℝ) ≤ ρ := by
    have:= ZQ hρ
    simpa [m] using this
  have o2 :
      ∃ C > 0, ∀ z: ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) :=
    vcL (f:= f) (H:= H) (ρ := ρ) (τ := τ)
      (m:= m) hρ bf hτ f6 hτ_nonneg c5 d1 hnot h_sum b7 j2
  have aa :
      ∃ C > 0, ∀ z: ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (m + 1)):= by
    exact Real.vdc
      (f:= H) (r:= λ z: ℂ ↦ 1 + ‖z‖)
      (λ z ↦ by linarith [norm_nonneg z]) gb o2
  rcases vdq (H:= H) (n:= m + 1)
      d1 ga aa with
    ⟨P, hPn, hHP⟩
  have zr:    P.natDegree ≤ m:= by
    have d8     :
        ∃ C > 0, ∀ z: ℂ,
          ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ):= by
      rcases o2 with ⟨C, d4, hC⟩
      exact ⟨C, d4, λ z ↦ by simpa [hHP z] using (hC z)⟩
    have:= vcU hτ_nonneg P d8
    simpa [g2] using this
  refine ⟨P, ?_, ?_⟩
  · have: P.degree ≤ m:= Polynomial.degree_le_of_natDegree_le zr
    simpa [m] using this
  · intro z
    have hH' : H z = Complex.exp (Polynomial.eval z P):= by simpa using (hHP z)
    simpa [hH', mul_assoc, mul_left_comm, mul_comm, m] using (j2 z)
end Complex.Hadamard
end
end
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.Hadamard
def vaP (ρ : ℝ) (f: ℂ → ℂ): Prop :=
    Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
  ∃ C > 0, ∀ z: ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))
namespace vaP
theorem differentiable {ρ : ℝ} {f: ℂ → ℂ} (h: vaP ρ f) :
    Differentiable ℂ f :=
  h.1
theorem exists_bound {ρ ε : ℝ} {f: ℂ → ℂ} (h: vaP ρ f)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ z: ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε
theorem vdZ {ρ τ : ℝ} {f: ℂ → ℂ} (h: vaP ρ f)
    (hτ : ρ < τ) (hτ_nonneg: 0 ≤ τ) :
    ∃ C' > 0, ∀ z: ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ := by
  rcases h.exists_bound (XE.2 hτ) with ⟨C, d4, hC⟩
  have a5: ∀ z: ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ):= by
    intro z
    simpa [ZT] using (hC z)
  exact Real.vca (f:= f)
    (r:= λ z: ℂ ↦ 1 + ‖z‖) d4 hτ_nonneg
    (λ z ↦ by linarith [norm_nonneg z]) a5
theorem vcW {ρ : ℝ} {f: ℂ → ℂ}
    (h: vaP ρ f) (hρ : 0 ≤ ρ) (hnot: ∃ z: ℂ, f z ≠ 0) :
    Summable (λ p: vab f (Set.univ: Set ℂ) ↦
      ‖vaa p‖⁻¹ ^ (Nat.floor ρ + 1)):= by
  rcases Real.vaG hρ with
    ⟨τ, hτ, _hτ_lt, hτ_nonneg, g2⟩
  have s8 :
      ∃ C' > 0, ∀ z: ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    h.vdZ hτ hτ_nonneg
  have gq :=
    vaZ
      (f:= f) (ρ := τ) hτ_nonneg h.differentiable hnot s8
  simpa [g2] using gq
end vaP
theorem veu {f: ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot: ∃ z: ℂ, f z ≠ 0)
    (j5: vaP ρ f) :
    ∃ (P: Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z: ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            vac (Nat.floor ρ) f (Set.univ: Set ℂ) z:= by
  classical
  let c5: Differentiable ℂ f:= j5.differentiable
  set m: ℕ := Nat.floor ρ
  rcases Real.vaG hρ with
    ⟨τ, hτ, f6, hτ_nonneg, s9⟩
  have g2 : Nat.floor τ = m:= by
    simpa [m] using s9
  have s8 :
      ∃ C' > 0, ∀ z: ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    j5.vdZ hτ hτ_nonneg
  rcases vem (f:= f) (ρ := τ) hτ_nonneg
      c5 hnot s8 with
    ⟨P, t4, f3⟩
  refine ⟨P, ?_, ?_⟩
  · simpa [m, g2] using t4
  · intro z
    simpa [m, g2] using f3 z
end Complex.Hadamard
end
end
section
namespace Polynomial
theorem vhn (P: ℂ[X]) (z: ℂ) :
    logDeriv (λ w: ℂ ↦ Complex.exp (Polynomial.eval w P)) z =
      Polynomial.eval z P.derivative:= by
  have j8     :
      deriv (λ w: ℂ ↦ Complex.exp (Polynomial.eval w P)) z =
        Complex.exp (Polynomial.eval z P) * Polynomial.eval z P.derivative:= by
    simpa [Function.comp_def, mul_comm] using
      ((Complex.hasDerivAt_exp (Polynomial.eval z P)).comp z (P.hasDerivAt z)).deriv
  rw [logDeriv_apply, j8]
  field_simp [Xa (Polynomial.eval z P)]
end Polynomial
end
section
namespace Erdos985.Analytic.HadamardAux
open Complex.Hadamard
variable {f: ℂ → ℂ}
lemma vhT (hf: Differentiable ℂ f) (p: vab f Set.univ) :
    f (vaa p) = 0:= by
  have h:= vbm p
  rw [vaw hf] at h
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by exact_mod_cast h)
noncomputable def viL (hf: Differentiable ℂ f) (p: vab f Set.univ) :
    {ρ : ℂ // f ρ = 0} :=
  ⟨vaa p, vhT hf p⟩
lemma vfZ {E: Type*} [NormedAddCommGroup E]
    (hf: Differentiable ℂ f) (i7: f 0 ≠ 0) (g: ℂ → E) {a: E}
    (h: HasSum (λ p: vab f Set.univ ↦ g (vaa p)) a) :
    HasSum (λ ρ : {ρ : ℂ // f ρ = 0} ↦ analyticOrderNatAt f ρ • g ρ) a:= by
  classical
  set π := viL hf
  have h' := (Equiv.sigmaFiberEquiv π).hasSum_iff.mpr h
  refine h'.sigma λ ρ ↦ ?_
  have tq: ∀ p, π p = ρ ↔ p ∈ vad f (ρ : ℂ):= by
    intro p
    rw [vai]
    simp [π, viL, Subtype.ext_iff]
  let _: Fintype {p // π p = ρ} :=
    Fintype.subtype (vad f (ρ : ℂ)) (λ p ↦ (tq p).symm)
  have k4: (ρ : ℂ) ≠ 0:= λ h0 ↦ i7 (by simpa [h0] using ρ.2)
  have g7: Fintype.card {p // π p = ρ} = analyticOrderNatAt f ρ := by
    rw [← vaA hf k4]
    exact Fintype.card_of_subtype _ (λ p ↦ (tq p).symm)
  have hc: ∀ c: {p // π p = ρ},
      g (vaa ((Equiv.sigmaFiberEquiv π) ⟨ρ, c⟩)) = g ρ := by
    intro c
    have: vaa c.1 = ρ := congrArg Subtype.val c.2
    simp [Equiv.sigmaFiberEquiv_apply, this]
  simp only [Function.comp_def, hc]
  rw [← g7]
  convert hasSum_fintype (λ _: {p // π p = ρ} ↦ g ρ) using 1
  simp
lemma vfR (hf: Differentiable ℂ f) (i7: f 0 ≠ 0)
    (b7: ∃ C: ℝ, ∀ z: ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    vaP 1 f:= by
  obtain ⟨C, hC⟩ := b7
  have d4: 0 < C:= by
    have h0:= hC 0
    simp only [norm_zero, mul_zero, zero_mul, Real.exp_zero, mul_one] at h0
    exact Qf (Qj.2 i7) h0
  refine ⟨hf, λ ε hε ↦ ?_⟩
  refine ⟨|Real.log C| + C * (1 + 1 / ε) + 1, by positivity, λ z ↦ ?_⟩
  set r:= ‖z‖
  have hr: 0 ≤ r:= norm_nonneg z
  have h1: 1 ≤ 1 + r:= by linarith
  set Y:= (1 + r) ^ ((1: ℝ) + ε)
  have hA: 1 + r ≤ Y:= Real.self_le_rpow_of_one_le h1 (by linarith)
  have hB: 1 ≤ Y:= Qc h1 hA
  have b2: Real.log (r + 2) ≤ 1 + (1 + r) ^ ε / ε := by
    have h4: Real.log (r + 2) ≤ Real.log 2 + Real.log (1 + r):= by
      rw [← Qu (by norm_num) (by linarith)]
      exact Qk (by linarith) (by nlinarith)
    have h2: Real.log 2 ≤ 1:= by have:= Zd; linarith
    have h3:= Real.log_le_rpow_div (by linarith: (0: ℝ) ≤ 1 + r) hε
    linarith
  have a1: (1 + r) * (1 + r) ^ ε = Y:= by
    simp only [Y]
    rw [Zf (by linarith), ZG]
  have e1: Real.log C ≤ |Real.log C| * Y :=
    Qc (le_abs_self _) (ZO (Z7 _) hB)
  have e2: C * r * Real.log (r + 2) ≤ C * (1 + 1 / ε) * Y:= by
    calc C * r * Real.log (r + 2) ≤ C * (1 + r) * (1 + (1 + r) ^ ε / ε):= by
          gcongr
          · exact Qs (by linarith)
          · linarith
      _ = C * ((1 + r) + ((1 + r) * (1 + r) ^ ε) / ε):= by ring
      _ = C * ((1 + r) + Y / ε):= by rw [a1]
      _ ≤ C * (Y + Y / ε):= by gcongr
      _ = C * (1 + 1 / ε) * Y:= by ring
  calc ‖f z‖ ≤ C * Real.exp (C * r * Real.log (r + 2)):= hC z
    _ = Real.exp (Real.log C + C * r * Real.log (r + 2)):= by
      rw [Real.exp_add, Zt d4]
    _ ≤ Real.exp ((|Real.log C| + C * (1 + 1 / ε) + 1) * Y):= by
      gcongr
      have: (|Real.log C| + C * (1 + 1 / ε) + 1) * Y
          = |Real.log C| * Y + C * (1 + 1 / ε) * Y + Y:= by ring
      rw [this]
      linarith
end Erdos985.Analytic.HadamardAux
end
section
namespace Erdos985.Analytic
open Complex.Hadamard HadamardAux
theorem vcM {f: ℂ → ℂ} (hf: Differentiable ℂ f) (i7: f 0 ≠ 0)
    (b7: ∃ C: ℝ, ∀ z: ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    (∀ ε : ℝ, 0 < ε → Summable λ ρ : {ρ : ℂ // f ρ = 0} ↦
        (analyticOrderNatAt f ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + ε)) ∧
    ∃ b: ℂ, ∀ z: ℂ, f z ≠ 0 →
      Summable (λ ρ : {ρ : ℂ // f ρ = 0} ↦
        (analyticOrderNatAt f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)) ∧
      deriv f z / f z = b + ∑' ρ : {ρ : ℂ // f ρ = 0},
        (analyticOrderNatAt f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ):= by
  have kz:= vfR hf i7 b7
  have hnot: ∃ z, f z ≠ 0:= ⟨0, i7⟩
  have ah: Summable (λ p: vab f Set.univ ↦
      ‖vaa p‖⁻¹ ^ (2: ℕ)):= by
    simpa [XA] using kz.vcW (by norm_num) hnot
  constructor
  · intro ε hε
    obtain ⟨C', w2, b2⟩ :=
      kz.vdZ (τ := 1 + ε / 2) (by linarith) (by linarith)
    have hs:= vaE (τ := 1 + ε)
      (by linarith) (by linarith) hf hnot ⟨C', w2, b2⟩
    have hW:= vfZ hf i7 (λ x: ℂ ↦ ‖x‖⁻¹ ^ (1 + ε)) hs.hasSum
    refine hW.summable.congr λ ρ ↦ ?_
    simp [nsmul_eq_mul, Real.inv_rpow (norm_nonneg _), div_eq_mul_inv]
  · obtain ⟨P, t4, f3⟩ :=
      veu (by norm_num: (0: ℝ) ≤ 1) hnot kz
    refine ⟨P.coeff 1, λ z hz ↦ ?_⟩
    have m3 : ∀ p: vab f Set.univ, z ≠ vaa p :=
      λ p h ↦ hz (h ▸ vhT hf p)
    have hS:= vaM ah m3
    have hW:= vfZ hf i7 (λ x: ℂ ↦ 1 / (z - x) + 1 / x) hS.hasSum
    simp only [nsmul_eq_mul] at hW
    refine ⟨hW.summable, ?_⟩
    rw [hW.tsum_eq]
    have h0: analyticOrderNatAt f 0 = 0:= by
      by_contra h
      exact i7 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    set G: ℂ → ℂ := vac 1 f Set.univ with hG
    have mo: f = λ w ↦ Complex.exp (Polynomial.eval w P) * G w:= by
      funext w
      simpa [h0, G, XA] using f3 w
    have iz: DifferentiableAt ℂ (λ w: ℂ ↦ Complex.exp (Polynomial.eval w P)) z :=
      (P.differentiable.differentiableAt (x:= z)).cexp
    have vt: G z ≠ 0:= vbk 1 f ah m3
    have hGd: DifferentiableAt ℂ G z:= vcz 1 f ah z
    have hP1: Polynomial.eval z P.derivative = P.coeff 1:= by
      have zg : P.degree ≤ 1:= by simpa [XA] using t4
      rw [Polynomial.eq_X_add_C_of_degree_le_one zg]
      simp
    have hL: logDeriv f z = logDeriv (λ w: ℂ ↦ Complex.exp (Polynomial.eval w P) * G w) z:= by
      conv_lhs => rw [mo]
    rw [← logDeriv_apply, hL, logDeriv_mul (f:= λ w: ℂ ↦ Complex.exp (Polynomial.eval w P)) (g:= G) z
        (Xa _) vt iz hGd,
      Polynomial.vhn, hP1,
      vbA ah m3]
end Erdos985.Analytic
end
section
open Complex MeasureTheory Set
namespace Erdos985.Analytic.PerronKernel
noncomputable def cesaro (t: ℝ): ℂ := ((max 0 (1 - t): ℝ): ℂ)
lemma vhp: Continuous cesaro:= by
  unfold cesaro; fun_prop
lemma vfJ {t: ℝ} (ht: t ∈ Ioi (0: ℝ)) :
    cesaro t = indicator (Ioc 0 1) (λ _ ↦ 1: ℝ → ℂ) t
      - indicator (Ioc 0 1) (λ t ↦ (t: ℂ) ^ (1: ℂ): ℝ → ℂ) t:= by
  simp only [mem_Ioi] at ht
  unfold cesaro
  by_cases h1: t ≤ 1
  · have hm: t ∈ Ioc (0: ℝ) 1:= ⟨ht, h1⟩
    rw [Q4 hm, Q4 hm, cpow_one, ZL (by linarith)]
    push_cast; ring
  · have hm: t ∉ Ioc (0: ℝ) 1:= λ h ↦ h1 h.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, Zy (by linarith)]
    simp
lemma vfB {s: ℂ} (hs: 0 < s.re): HasMellin cesaro s (1 / (s * (s + 1))):= by
  have h1:= hasMellin_one_Ioc hs
  have h2:= hasMellin_cpow_Ioc (1: ℂ) (s:= s) (by simp; linarith)
  have h:= hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h
  have r5: s ≠ 0:= by rintro rfl; simp at hs
  have u8: s + 1 ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  have j3: 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)):= by field_simp; ring
  rw [j3] at h
  refine ⟨?_, ?_⟩
  · have:= h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (λ t ht ↦ ?_) measurableSet_Ioi
    simp only [vfJ ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (λ t ht ↦ ?_)
    simp only [vfJ ht]
lemma denom_ne_zero (c: ℝ) (hc: 0 < c) (t: ℝ) :
    ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1) ≠ 0:= by
  have h0: ((c: ℂ) + t * I) ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  have h1: ((c: ℂ) + t * I + 1) ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  exact QL h0 h1
lemma viA (c: ℝ) (hc: 0 < c) (t: ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)‖ := by
  have hs: ‖(c: ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2:= by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have u8: ‖(c: ℂ) + t * I‖ ^ 2 ≤ ‖(c: ℂ) + t * I + 1‖ ^ 2:= by
    rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have sz: ‖(c: ℂ) + t * I‖ ≤ ‖(c: ℂ) + t * I + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) Xs).1 u8
  rw [norm_mul]
  calc min (c ^ 2) 1 * (1 + t ^ 2) ≤ c ^ 2 + t ^ 2:= by
        rcases Zo (c ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith [Qx t]
        · rw [min_eq_right h]; linarith
    _ = ‖(c: ℂ) + t * I‖ * ‖(c: ℂ) + t * I‖ := by rw [← hs]; ring
    _ ≤ _:= Qa sz (norm_nonneg _)
lemma vgF (c: ℝ) (hc: 0 < c) :
    Continuous λ t: ℝ ↦ 1 / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)) :=
  by
  have h1: Continuous λ t: ℝ ↦ ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1):= by
    have h0: Continuous λ t: ℝ ↦ (c: ℂ) + t * I :=
      Qd.add (continuous_ofReal.mul Qd)
    exact h0.mul (h0.add Qd)
  exact Continuous.div (f:= λ _ ↦ (1:ℂ)) Qd h1 (denom_ne_zero c hc)
lemma vde (c: ℝ) (hc: 0 < c) :
    Integrable λ t: ℝ ↦ 1 / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)):= by
  have hm: 0 < min (c ^ 2) 1:= XH (by positivity) ZX
  refine Xr ((integrable_inv_one_add_sq).const_mul (min (c ^ 2) 1)⁻¹)
    (vgF c hc).aestronglyMeasurable (Qe λ t ↦ ?_)
  rw [norm_div, norm_one]
  have h:= viA c hc t
  have a0: 0 < min (c ^ 2) 1 * (1 + t ^ 2):= by positivity
  calc 1 / ‖((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)‖ ≤ 1 / (min (c ^ 2) 1 * (1 + t ^ 2)) :=
        Qy a0 h
    _ = (min (c ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := by rw [one_div, Wl]
theorem vfl (y c: ℝ) (hy: 0 < y) (hc: 0 < c) :
    (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ,
      (y: ℂ) ^ ((c: ℂ) + t * I) / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y): ℝ):= by
  have bh: ∀ t: ℝ, mellin cesaro ((c: ℂ) + t * I)
      = 1 / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)):= λ t ↦
    (vfB (s:= (c: ℂ) + t * I) (by simpa using hc)).2
  have n5: MellinConvergent cesaro (c: ℂ):= (vfB (by simpa using hc)).1
  have dy: VerticalIntegrable (mellin cesaro) c:= by
    unfold VerticalIntegrable
    simp_rw [bh]
    exact vde c hc
  have c1:= mellinInv_mellin_eq (E:= ℂ) c cesaro (x:= 1 / y) (by positivity) n5 dy
    vhp.continuousAt
  have hint: (∫ t: ℝ,
      (y: ℂ) ^ ((c: ℂ) + t * I) / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)))
      = ∫ t: ℝ, (((1 / y: ℝ)): ℂ) ^ (-((c: ℂ) + t * I)) • mellin cesaro ((c: ℂ) + t * I):= by
    congr 1
    funext t
    rw [bh t, smul_eq_mul, ofReal_div, ofReal_one, one_div (y: ℂ),
      inv_cpow_ofReal_nonneg hy.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at c1
  rw [ZD] at c1
  have h2: ((1 / (2 * Real.pi): ℝ): ℂ) = 1 / (2 * (Real.pi: ℂ)):= by push_cast; ring
  rw [h2] at c1
  exact c1
end Erdos985.Analytic.PerronKernel
end
section
open Complex MeasureTheory Set Filter
namespace Erdos985.Analytic.PerronKernel
theorem vgL (y c: ℝ) (hy: 0 < y) (hc: 0 < c) :
    ∫ t: ℝ, (y: ℂ) ^ ((c: ℂ) + t * I) / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))
      = 2 * Real.pi * (if 1 ≤ y then 1 - 1 / y else 0):= by
  have h:= vfl y c hy hc
  have r6: (2 * (Real.pi: ℂ)) ≠ 0:= by
    have:= Zq; exact QL Xs (ofReal_ne_zero.2 this.ne')
  have h' : (∫ t: ℝ, (y: ℂ) ^ ((c: ℂ) + t * I) / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)))
      = 2 * Real.pi * ((max 0 (1 - 1 / y): ℝ): ℂ):= by
    rw [← h, ← mul_assoc, Z5 r6, one_mul]
  rw [h']
  congr 1
  split_ifs with h1
  · rw [ZL (by rw [QX, Zi hy]; exact h1)]
  · rw [Zy (by
      rw [sub_nonpos, le_div_iff₀ hy]; linarith)]
noncomputable def K (c y t: ℝ): ℂ :=
  (y: ℂ) ^ ((c: ℂ) + t * I) / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))
lemma vje (c y t: ℝ) (hy: 0 < y) :
    ‖K c y t‖ = y ^ c * ‖1 / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))‖ := by
  unfold K
  rw [Xd, norm_mul, Ze hy]
  simp
lemma vhj (c y: ℝ) (hc: 0 < c) (hy: 0 < y): Integrable (K c y):= by
  have b4: Continuous (K c y):= by
    unfold K
    have h0: Continuous λ t: ℝ ↦ (c: ℂ) + t * I :=
      Qd.add (continuous_ofReal.mul Qd)
    have h1: Continuous λ t: ℝ ↦ ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1) :=
      h0.mul (h0.add Qd)
    exact (h0.const_cpow (Or.inl (ofReal_ne_zero.2 hy.ne'))).div h1 (denom_ne_zero c hc)
  refine Xr ((vde c hc).norm.const_mul (y ^ c))
    b4.aestronglyMeasurable (Qe λ t ↦ ?_)
  rw [vje c y t hy]
lemma vie (c y: ℝ) (hy: 0 < y) :
    ∫ t: ℝ, ‖K c y t‖ = y ^ c * ∫ t: ℝ, ‖1 / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))‖ := by
  simp_rw [vje c y _ hy]
  rw [integral_const_mul]
lemma viQ (a: ℕ → ℂ) (c t: ℝ) (N n: ℕ) (hN: 1 ≤ N) :
    LSeries.term a ((c: ℂ) + t * I) n * ((N: ℂ) ^ ((c: ℂ) + t * I)
        / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)))
      = if n = 0 then 0 else a n * K c ((N: ℝ) / n) t:= by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold K
    have b6: (0: ℝ) < n:= Xm.2 (Zp hn)
    have hnc: (n: ℂ) ^ ((c: ℂ) + t * I) ≠ 0:= by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv ((N: ℝ): ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg b6.le, ofReal_natCast,
      ofReal_natCast]
    field_simp
theorem vhU (a: ℕ → ℂ) (c: ℝ) (hc: 0 < c)
    (ha: Summable λ n: ℕ ↦ ‖a n‖ / (n: ℝ) ^ c) (N: ℕ) (hN: 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, a n * (1 - (n: ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t: ℝ, LSeries a ((c: ℂ) + t * I) * (N: ℂ) ^ ((c: ℂ) + t * I)
          / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)):= by
  set C:= ∫ t: ℝ, ‖1 / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))‖ with hC
  have wa: 0 ≤ C:= Z1 λ _ ↦ norm_nonneg _
  have hN0: (0: ℝ) < N:= by exact_mod_cast hN
  have a0: ∀ n: ℕ, n ≠ 0 → (0: ℝ) < (N: ℝ) / n:= λ n hn ↦
    div_pos hN0 (Xm.2 (Zp hn))
  let G: ℕ → ℝ → ℂ := λ n t ↦ if n = 0 then 0 else a n * K c ((N: ℝ) / n) t
  have vs: ∀ n, Integrable (G n):= by
    intro n
    by_cases hn: n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]; exact (vhj c _ hc (a0 n hn)).const_mul _
  have qq: ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * (((N: ℝ) / n) ^ c * C):= by
    intro n
    by_cases hn: n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul, vie c _ (a0 n hn)]
  have c4: Summable λ n ↦ ∫ t, ‖G n t‖ := by
    refine QE (λ n ↦ Z1 λ _ ↦ norm_nonneg _)
      (λ n ↦ ?_) (ha.mul_left ((N: ℝ) ^ c * C))
    rw [qq]
    split_ifs with hn
    · have: 0 ≤ ‖a n‖ / (n: ℝ) ^ c:= QD (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hN0.le (Qi n)]
      apply QA
      ring
  have mo:   (λ t: ℝ ↦ LSeries a ((c: ℂ) + t * I) * (N: ℂ) ^ ((c: ℂ) + t * I)
        / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))) = λ t ↦ ∑' n, G n t:= by
    funext t
    rw [Q0, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact viQ a c t N n hN
  have zw: ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ (N: ℝ) / n then 1 - 1 / ((N: ℝ) / n) else 0: ℝ): ℂ)):= by
    intro n
    by_cases hn: n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      unfold K
      rw [vgL _ c (a0 n hn) hc]
  rw [mo, ← Zu vs c4]
  simp_rw [zw]
  rw [tsum_eq_sum (s:= Finset.Ioo 0 N), QO]
  · refine Zx rfl λ n hn ↦ ?_
    rw [Finset.mem_Ioo] at hn
    have b6: n ≠ 0:= by omega
    have a4: 1 ≤ (N: ℝ) / n:= by
      rw [X2 (Xm.2 (by omega))]; exact_mod_cast hn.2.le
    simp only [b6, a4, ↓reduceIte]
    have r6: (Real.pi: ℂ) ≠ 0:= ofReal_ne_zero.2 Zq.ne'
    have hnc: (n: ℂ) ≠ 0:= by exact_mod_cast b6
    have hNc: (N: ℂ) ≠ 0:= by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Ioo] at hn
    by_cases b6: n = 0
    · simp [b6]
    · simp only [b6, ↓reduceIte]
      have hnN: N ≤ n:= by omega
      rcases eq_or_lt_of_le hnN with h | h
      · subst h
        have hNc: ((N: ℝ): ℂ) ≠ 0:= by exact_mod_cast b6
        simp [div_self (show (N: ℝ) ≠ 0 by exact_mod_cast b6)]
      · have c0: ¬ 1 ≤ (N: ℝ) / n:= by
          rw [not_le, div_lt_one (Xm.2 (by omega))]; exact_mod_cast h
        simp [c0]
end Erdos985.Analytic.PerronKernel
end
section
open Complex MeasureTheory Set Filter Topology
namespace Erdos985.Analytic.PerronKernel
noncomputable def ver (w: ℂ) (t: ℝ): ℂ :=
  (t: ℂ) ^ (-w) / (w * (w + 1)) - 1 / w + (t: ℂ) / (1 + w)
noncomputable def vdn (w: ℂ) (t: ℝ): ℂ := if t ≤ 1 then ver w t else 0
lemma viU (w: ℂ) (k6: w ≠ 0) (i4: w ≠ -1): ver w 1 = 0:= by
  have h1: w + 1 ≠ 0:= λ h ↦ i4 (Z6 h)
  have h2: 1 + w ≠ 0:= by rwa [add_comm]
  unfold ver
  simp only [ofReal_one, one_cpow]
  field_simp
  ring
lemma vfI (w: ℂ) {t: ℝ} (ht: t ∈ Ioi (0: ℝ)) :
    vdn w t = (1 / (w * (w + 1))) • indicator (Ioc 0 1) (λ t ↦ (t: ℂ) ^ (-w): ℝ → ℂ) t
      - (1 / w) • indicator (Ioc 0 1) (λ _ ↦ 1: ℝ → ℂ) t
      + (1 / (1 + w)) • indicator (Ioc 0 1) (λ t ↦ (t: ℂ) ^ (1: ℂ): ℝ → ℂ) t:= by
  simp only [mem_Ioi] at ht
  unfold vdn ver
  by_cases h1: t ≤ 1
  · have hm: t ∈ Ioc (0: ℝ) 1:= ⟨ht, h1⟩
    simp only [h1, ↓reduceIte]
    rw [Q4 hm, Q4 hm, Q4 hm, cpow_one]
    simp only [smul_eq_mul]
    ring
  · have hm: t ∉ Ioc (0: ℝ) 1:= λ h ↦ h1 h.2
    simp only [h1, ↓reduceIte]
    rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm]
    simp
lemma vfE {s w: ℂ} (hs: 0 < s.re) (hsw: w.re < s.re) (k6: w ≠ 0)
    (i4: w ≠ -1): HasMellin (vdn w) s (1 / ((s - w) * s * (s + 1))):= by
  have hA:= hasMellin_cpow_Ioc (-w) (s:= s) (by simp; linarith)
  have hB:= hasMellin_one_Ioc hs
  have hC:= hasMellin_cpow_Ioc (1: ℂ) (s:= s) (by simp; linarith)
  have hA' := hasMellin_const_smul hA.1 (1 / (w * (w + 1)))
  have hB' := hasMellin_const_smul hB.1 (1 / w)
  have w2 := hasMellin_const_smul hC.1 (1 / (1 + w))
  have oh:= hasMellin_sub hA'.1 hB'.1
  have h:= hasMellin_add oh.1 w2.1
  rw [oh.2, hA'.2, hB'.2, w2.2, hA.2, hB.2, hC.2] at h
  have r5: s ≠ 0:= by rintro rfl; simp at hs
  have u8: s + 1 ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  have b94: s - w ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  have b85 : s + -w ≠ 0:= by rwa [← sub_eq_add_neg]
  have h1: w + 1 ≠ 0:= λ h ↦ i4 (Z6 h)
  have h2: 1 + w ≠ 0:= by rwa [add_comm]
  have j3: (1 / (w * (w + 1))) • (1 / (s + -w)) - (1 / w) • (1 / s)
      + (1 / (1 + w)) • (1 / (s + 1)) = 1 / ((s - w) * s * (s + 1)):= by
    simp only [smul_eq_mul, ← sub_eq_add_neg]
    field_simp
    ring
  rw [j3] at h
  refine ⟨?_, ?_⟩
  · have:= h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (λ t ht ↦ ?_) measurableSet_Ioi
    simp only [vfI w ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (λ t ht ↦ ?_)
    simp only [vfI w ht]
lemma vgT (w: ℂ) (k6: w ≠ 0) (i4: w ≠ -1) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (vdn w) x₀ := by
  set a:= min (x₀ / 2) (1 / 2) with ha
  have f5: 0 < a:= XH (by positivity) (by norm_num)
  have ha1: a ≤ 1:= (ZK _ _).trans (by norm_num)
  have hax: a < x₀ := (ZU _ _).trans_lt (by linarith)
  let g: ℝ → ℂ := λ t ↦ if t ≤ 1 then ver w (max t a) else 0
  have hE: Continuous λ t: ℝ ↦ ver w (max t a):= by
    have hm: Continuous λ t: ℝ ↦ max t a:= Xb.max Qd
    have a6: Continuous λ t: ℝ ↦ ((max t a: ℝ): ℂ) ^ (-w):= by
      refine continuous_iff_continuousAt.2 λ t ↦ ?_
      refine ContinuousAt.cpow (continuous_ofReal.comp hm).continuousAt continuousAt_const ?_
      exact ofReal_mem_slitPlane.2 (Qf f5 (Qo _ _))
    unfold ver
    exact ((a6.div_const _).sub Qd).add
      ((continuous_ofReal.comp hm).div_const _)
  have hg: Continuous g:= by
    refine continuous_if_le Xb Qd hE.continuousOn
      Qd.continuousOn (λ t ht ↦ ?_)
    rw [ht, Zy ha1]
    exact viU w k6 i4
  have dm: g =ᶠ[𝓝 x₀] vdn w:= by
    filter_upwards [Ioi_mem_nhds hax] with t ht
    simp only [g, vdn, Zy (Qg (mem_Ioi.1 ht))]
  exact hg.continuousAt.congr dm
lemma vfw (c: ℝ) (hc: 0 < c) (w: ℂ) (hw: w.re < c) :
    Integrable λ t: ℝ ↦
      1 / (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)):= by
  have hδ : 0 < c - w.re:= by linarith
  have d5: ∀ t: ℝ, ((c: ℂ) + t * I - w) ≠ 0:= by
    intro t h; have:= congrArg Complex.re h; simp at this; linarith
  have b4:    Continuous λ t: ℝ ↦
      1 / (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)):= by
    have h0: Continuous λ t: ℝ ↦ (c: ℂ) + t * I :=
      Qd.add (continuous_ofReal.mul Qd)
    have h1: Continuous λ t: ℝ ↦
        ((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1) :=
      ((h0.sub Qd).mul h0).mul (h0.add Qd)
    refine Continuous.div (f:= λ _ ↦ (1:ℂ)) Qd h1 (λ t ↦ ?_)
    rw [mul_assoc]
    exact QL (d5 t) (denom_ne_zero c hc t)
  refine Xr ((vde c hc).norm.const_mul (c - w.re)⁻¹)
    b4.aestronglyMeasurable (Qe λ t ↦ ?_)
  have bo: c - w.re ≤ ‖(c: ℂ) + t * I - w‖ := by
    have:= Xf ((c: ℂ) + t * I - w); simpa using this
  rw [mul_assoc, norm_div, norm_div, norm_one, norm_mul]
  rw [← XY, ← one_div (c - w.re)]
  exact Qb (Qy hδ bo)
    (one_div_nonneg.2 (norm_nonneg _))
theorem vgY (x c: ℝ) (hx: 1 ≤ x) (hc: 0 < c) (w: ℂ) (hw: w.re < c)
    (k6: w ≠ 0) (i4: w ≠ -1) :
    (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ,
      (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))
      = (x: ℂ) ^ w / (w * (w + 1)) - 1 / w + (x: ℂ) ^ (-1: ℂ) / (1 + w):= by
  have a2: 0 < x:= by linarith
  have bh: ∀ t: ℝ, mellin (vdn w) ((c: ℂ) + t * I)
      = 1 / (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)):= λ t ↦
    (vfE (s:= (c: ℂ) + t * I) (by simpa using hc) (by simpa using hw) k6 i4).2
  have n5: MellinConvergent (vdn w) (c: ℂ) :=
    (vfE (by simpa using hc) (by simpa using hw) k6 i4).1
  have dy: VerticalIntegrable (mellin (vdn w)) c:= by
    unfold VerticalIntegrable
    simp_rw [bh]
    exact vfw c hc w hw
  have c1:= mellinInv_mellin_eq (E:= ℂ) c (vdn w) (x:= 1 / x) (by positivity) n5 dy
    (vgT w k6 i4 (by positivity))
  have hint: (∫ t: ℝ, (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)))
      = ∫ t: ℝ, (((1 / x: ℝ)): ℂ) ^ (-((c: ℂ) + t * I)) • mellin (vdn w) ((c: ℂ) + t * I):= by
    congr 1
    funext t
    rw [bh t, smul_eq_mul, ofReal_div, ofReal_one, one_div (x: ℂ),
      inv_cpow_ofReal_nonneg a2.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at c1
  rw [ZD] at c1
  have h2: ((1 / (2 * Real.pi): ℝ): ℂ) = 1 / (2 * (Real.pi: ℂ)):= by push_cast; ring
  rw [h2] at c1
  rw [c1]
  have a4: 1 / x ≤ 1:= by rw [Zi a2]; exact hx
  unfold vdn ver
  simp only [a4, ↓reduceIte]
  rw [ofReal_div, ofReal_one, one_div (x: ℂ), inv_cpow_ofReal_nonneg a2.le, cpow_neg, inv_inv,
    cpow_neg_one]
end Erdos985.Analytic.PerronKernel
end
section
open Complex MeasureTheory Set Filter Topology
namespace Erdos985.Analytic.PerronAux
lemma vgP {y: ℝ} (hy: 0 < y) (s: ℂ) :
    ((y⁻¹ : ℝ): ℂ) ^ (-s) = (y: ℂ) ^ s:= by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hy.le]; exact Xn.symm),
    cpow_neg, inv_inv]
theorem vhK {f: ℝ → ℂ} {F: ℂ → ℂ} {y c: ℝ} (hy: 0 < y)
    (hf: MellinConvergent f c) (hF: ∀ t: ℝ, mellin f (c + t * I) = F (c + t * I))
    (vv: Integrable λ t: ℝ ↦ F (c + t * I)) (hfc: ContinuousAt f y⁻¹) :
    (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ, (y: ℂ) ^ ((c: ℂ) + t * I) * F (c + t * I)
      = f y⁻¹ := by
  have hV: VerticalIntegrable (mellin f) c:= by
    unfold VerticalIntegrable
    simp_rw [hF]; exact vv
  have:= mellinInv_mellin_eq c f (Wm.2 hy) hf hV hfc
  rw [← this, mellinInv]
  simp_rw [hF, vgP hy, smul_eq_mul]
  rw [ZD]
  push_cast; ring
lemma vfi {h: ℝ → ℂ} {t: ℝ} (ht: 0 < t) (hh: ContinuousAt h t)
    (h1: t = 1 → h 1 = 0): ContinuousAt (indicator (Ioc 0 1) h) t:= by
  rcases lt_trichotomy t 1 with h' | rfl | h'
  · refine hh.congr ?_
    filter_upwards [Ioo_mem_nhds ht h'] with u hu
    rw [Q4 (show u ∈ Ioc (0:ℝ) 1 from ⟨hu.1, hu.2.le⟩)]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (hh.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ioc_mem_nhdsLE (show (0:ℝ) < 1 by norm_num)] with u hu
      rw [Q4 hu]
    · have: ContinuousWithinAt (λ _: ℝ ↦ (0: ℂ)) (Ici 1) 1:= continuousWithinAt_const
      refine this.congr_of_eventuallyEq ?_ (by simp [h1 rfl])
      filter_upwards [self_mem_nhdsWithin] with u hu
      rcases eq_or_lt_of_le (show (1:ℝ) ≤ u from hu) with rfl | f2
      · simp [h1 rfl]
      · rw [indicator_of_notMem (λ hm: u ∈ Ioc (0:ℝ) 1 ↦ absurd hm.2 (not_le.2 f2))]
  · refine continuousAt_const.congr (f:= λ _ ↦ (0:ℂ)) ?_
    filter_upwards [Ioi_mem_nhds h'] with u hu
    rw [indicator_of_notMem (λ hm: u ∈ Ioc (0:ℝ) 1 ↦ absurd hm.2 (not_le.2 (show 1 < u from hu)))]
noncomputable def P (a: ℂ): ℝ → ℂ := indicator (Ioc 0 1) (λ t: ℝ ↦ (t: ℂ) ^ a)
lemma veh (a: ℂ) {s: ℂ} (hs: 0 < s.re + a.re): HasMellin (P a) s (1 / (s + a)) :=
  hasMellin_cpow_Ioc a hs
lemma vhZ (α β γ a b d: ℂ) {s: ℂ} (ha: 0 < s.re + a.re) (hb: 0 < s.re + b.re)
    (hd: 0 < s.re + d.re) :
    HasMellin (indicator (Ioc 0 1) (λ t: ℝ ↦ α * (t: ℂ) ^ a + β * (t: ℂ) ^ b +
      γ * (t: ℂ) ^ d)) s (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d))):= by
  have e: indicator (Ioc 0 1) (λ t: ℝ ↦ α * (t: ℂ) ^ a + β * (t: ℂ) ^ b +
      γ * (t: ℂ) ^ d) = λ t ↦ (α • P a t + β • P b t) + γ • P d t:= by
    funext t
    by_cases ht: t ∈ Ioc (0:ℝ) 1 <;> simp [P, ht]
  rw [e]
  have h1:= veh a ha
  have h2:= veh b hb
  have h3:= veh d hd
  have k1:= hasMellin_const_smul h1.1 α
  have k2:= hasMellin_const_smul h2.1 β
  have k3:= hasMellin_const_smul h3.1 γ
  have k12:= hasMellin_add k1.1 k2.1
  have k:= hasMellin_add k12.1 k3.1
  refine ⟨k.1, ?_⟩
  rw [k.2, k12.2, k1.2, k2.2, k3.2, h1.2, h2.2, h3.2]
  simp [smul_eq_mul]
lemma viq (a: ℂ) (ha: -1 < a.re): IntegrableOn (P a) (Ioi 0):= by
  have:= (veh a (s:= 1) (by simp; linarith)).1
  unfold MellinConvergent at this
  refine this.congr_fun (λ t _ ↦ ?_) measurableSet_Ioi
  simp
lemma vib (a: ℂ) {s: ℂ} (ha: -1 < a.re) (hs: 0 < s.re + a.re) :
    HasMellin (λ t: ℝ ↦ (Real.log t: ℂ) * P a t) s (-1 / (s + a) ^ 2):= by
  have h7: LocallyIntegrableOn (P a) (Ioi 0):= (viq a ha).locallyIntegrableOn
  have s4: P a =O[atTop] (· ^ (-(s.re + 1))):= by
    refine EventuallyEq.trans_isBigO ?_ (Asymptotics.isBigO_zero _ _)
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [P, indicator_of_notMem (λ hm: t ∈ Ioc (0:ℝ) 1 ↦ absurd hm.2 (not_le.2 ht))]
  have a70: P a =O[𝓝[>] 0] (· ^ (-(-a.re))):= by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [P, Q4 (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.le⟩),
      Ze ht.1, neg_neg, one_mul,
      Real.norm_of_nonneg (Ql ht.1.le _)]
  obtain ⟨n5, fp⟩ := mellin_hasDerivAt_of_isBigO_rpow h7 s4 (by linarith) a70
    (by linarith)
  have d5: s + a ≠ 0:= by
    intro h; have:= congrArg re h; simp at this; linarith
  have dm: mellin (P a) =ᶠ[𝓝 s] λ z ↦ (z + a)⁻¹ := by
    have u9: IsOpen {z: ℂ | 0 < z.re + a.re} :=
      isOpen_lt Qd (ZI.add Qd)
    filter_upwards [u9.mem_nhds hs] with z hz
    rw [(veh a hz).2, one_div]
  have h2: HasDerivAt (λ z ↦ (z + a)⁻¹) (-1 / (s + a) ^ 2) s:= by
    have:= ((hasDerivAt_id s).add_const a).inv d5
    simp only [id] at this
    convert this using 1
    all_goals try with_reducible_and_instances rfl
  have h3:= (h2.congr_of_eventuallyEq dm).unique fp
  refine ⟨?_, ?_⟩
  · refine (n5).congr_fun (λ t _ ↦ ?_) measurableSet_Ioi
    simp [ZD]
  · rw [h3]; unfold mellin; congr 1
noncomputable def prof (κ a₀ α β γ a b d: ℂ): ℝ → ℂ :=
  indicator (Ioc 0 1) (λ t: ℝ ↦ κ * ((Real.log t: ℂ) * (t: ℂ) ^ a₀) +
    (α * (t: ℂ) ^ a + β * (t: ℂ) ^ b + γ * (t: ℂ) ^ d))
lemma vgg (κ a₀ α β γ a b d: ℂ) {s: ℂ} (oc : -1 < a₀.re) (ft : 0 < s.re + a₀.re)
    (ha: 0 < s.re + a.re) (hb: 0 < s.re + b.re) (hd: 0 < s.re + d.re) :
    HasMellin (prof κ a₀ α β γ a b d) s (κ * (-1 / (s + a₀) ^ 2) +
      (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d)))):= by
  have e: prof κ a₀ α β γ a b d = λ t ↦ κ • ((Real.log t: ℂ) * P a₀ t) +
      indicator (Ioc 0 1) (λ t: ℝ ↦ α * (t: ℂ) ^ a + β * (t: ℂ) ^ b +
      γ * (t: ℂ) ^ d) t:= by
    funext t
    by_cases ht: t ∈ Ioc (0:ℝ) 1 <;> simp [prof, P, ht]
  rw [e]
  have h1:= vib a₀ oc ft
  have k1:= hasMellin_const_smul h1.1 κ
  have h2:= vhZ α β γ a b d ha hb hd
  have k:= hasMellin_add k1.1 h2.1
  refine ⟨k.1, ?_⟩
  rw [k.2, k1.2, h1.2, h2.2, smul_eq_mul]
lemma vht (κ a₀ α β γ a b d: ℂ) {t: ℝ} (ht: 0 < t)
    (h1: t = 1 → α + β + γ = 0): ContinuousAt (prof κ a₀ α β γ a b d) t:= by
  refine vfi ht ?_ (λ h ↦ by simp [h1 h])
  have hc: ∀ e: ℂ, ContinuousAt (λ u: ℝ ↦ (u: ℂ) ^ e) t :=
    λ e ↦ continuousAt_ofReal_cpow_const t e (Or.inr ht.ne')
  have hl: ContinuousAt (λ u: ℝ ↦ (Real.log u: ℂ)) t :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')
  exact (continuousAt_const.mul (hl.mul (hc a₀))).add
    (((continuousAt_const.mul (hc a)).add (continuousAt_const.mul (hc b))).add
      (continuousAt_const.mul (hc d)))
theorem vhA {y c: ℝ} (hy: 0 < y) (κ a₀ α β γ a b d: ℂ)
    (oc : -1 < a₀.re) (ft : 0 < c + a₀.re) (ha: 0 < c + a.re) (hb: 0 < c + b.re)
    (hd: 0 < c + d.re) (h1: y⁻¹ = 1 → α + β + γ = 0) {F: ℂ → ℂ}
    (hF: ∀ t: ℝ, κ * (-1 / ((c: ℂ) + t * I + a₀) ^ 2) +
      (α * (1 / ((c: ℂ) + t * I + a)) + β * (1 / ((c: ℂ) + t * I + b)) +
        γ * (1 / ((c: ℂ) + t * I + d))) = F (c + t * I))
    (vv: Integrable λ t: ℝ ↦ F (c + t * I)) :
    (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ, (y: ℂ) ^ ((c: ℂ) + t * I) * F (c + t * I)
      = prof κ a₀ α β γ a b d y⁻¹ := by
  have f4: ∀ t: ℝ, ((c: ℂ) + t * I).re = c:= by intro t; simp
  refine vhK hy ?_ ?_ vv (vht _ _ _ _ _ _ _ _ (Wm.2 hy) h1)
  · exact (vgg κ a₀ α β γ a b d (s:= (c: ℂ)) oc (by simpa using ft)
      (by simpa using ha) (by simpa using hb) (by simpa using hd)).1
  · intro t
    rw [(vgg κ a₀ α β γ a b d (s:= (c: ℂ) + t * I) oc (by rw [f4]; exact ft)
      (by rw [f4]; exact ha) (by rw [f4]; exact hb) (by rw [f4]; exact hd)).2, hF]
end Erdos985.Analytic.PerronAux
end
section
open Complex MeasureTheory Set Filter Topology
namespace Erdos985.Analytic.PerronAux
lemma vfH (c t: ℝ): ‖(c: ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2:= by
  rw [Complex.sq_norm, normSq_add_mul_I]
lemma vfG (c t: ℝ): (c: ℂ) + t * I + 1 = ((c + 1: ℝ): ℂ) + t * I:= by
  push_cast; ring
lemma vgU (c t: ℝ): |t| ≤ ‖(c: ℂ) + t * I‖ := by
  simpa using Q2 ((c: ℂ) + t * I)
lemma vgn (c t: ℝ) (w: ℂ): c - w.re ≤ ‖(c: ℂ) + t * I - w‖ := by
  have:= Xf ((c: ℂ) + t * I - w)
  simpa using this
lemma vgf (c t: ℝ) (w: ℂ): |t - w.im| ≤ ‖(c: ℂ) + t * I - w‖ := by
  have:= Q2 ((c: ℂ) + t * I - w)
  simpa using this
lemma vis {c: ℝ} (_hc: 0 ≤ c) (t: ℝ): c ≤ ‖(c: ℂ) + t * I‖ := by
  have:= Xf ((c: ℂ) + t * I)
  simpa using this
lemma vgB {c: ℝ} (hc: 0 ≤ c) (t: ℝ) :
    ‖(c: ℂ) + t * I‖ ≤ ‖(c: ℂ) + t * I + 1‖ := by
  rw [vfG]
  have h1:= vfH c t
  have h2:= vfH (c + 1) t
  have:= norm_nonneg ((c: ℂ) + t * I)
  have:= norm_nonneg (((c + 1: ℝ): ℂ) + t * I)
  nlinarith
lemma vdG {c: ℝ} (hc: 0 ≤ c) (t: ℝ): 1 ≤ ‖(c: ℂ) + t * I + 1‖ := by
  rw [vfG]; have:= vis (c:= c + 1) (by linarith) t; linarith
lemma vfV (c t: ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖(c: ℂ) + t * I‖ ^ 2:= by
  rw [vfH]
  have h1: min (c ^ 2) 1 ≤ c ^ 2:= ZU _ _
  have h2: min (c ^ 2) 1 ≤ 1:= ZK _ _
  nlinarith [Qx t]
lemma veC {c: ℝ} (hc: 0 < c) (t: ℝ): (c: ℂ) + t * I ≠ 0:= by
  intro h; have:= congrArg re h; simp at this; linarith
lemma vbe {c: ℝ} (hc: 0 < c) (t: ℝ): (c: ℂ) + t * I + 1 ≠ 0:= by
  intro h; have:= congrArg re h; simp at this; linarith
lemma veo {c: ℝ} (t: ℝ) {w: ℂ} (hw: w.re < c): (c: ℂ) + t * I - w ≠ 0:= by
  intro h; have:= congrArg re h; simp at this; linarith
lemma vdY {c: ℝ} (hc: 0 < c) {G: ℝ → ℂ} (hG: Continuous G) {B: ℝ}
    (hB: ∀ t, ‖G t‖ ≤ B) :
    Integrable λ t: ℝ ↦ G t / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)):= by
  have hm: 0 < min (c ^ 2) 1:= XH (by positivity) ZX
  have wc: 0 ≤ B:= (norm_nonneg _).trans (hB 0)
  refine (integrable_inv_one_add_sq.const_mul (B / min (c ^ 2) 1)).mono' ?_ (Ww _ ?_)
  · refine (hG.div (by fun_prop) λ t ↦ ?_).aestronglyMeasurable
    exact QL (veC hc t) (vbe hc t)
  · intro t
    rw [norm_div, norm_mul]
    have hs:= vfV c t
    have h1:= vgB hc.le t
    have a0: 0 < ‖(c: ℂ) + t * I‖ := Qj.2 (veC hc t)
    have b86: 0 < ‖(c: ℂ) + t * I + 1‖ := Qj.2 (vbe hc t)
    have key: min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖(c: ℂ) + t * I‖ * ‖(c: ℂ) + t * I + 1‖ := by
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc ‖G t‖ ≤ B:= hB t
      _ = B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ * (min (c ^ 2) 1 * (1 + t ^ 2)):= by
          field_simp
      _ ≤ B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ *
          (‖(c: ℂ) + t * I‖ * ‖(c: ℂ) + t * I + 1‖):= by
          gcongr
lemma vce {c: ℝ} (hc: 0 < c) {G: ℝ → ℂ} (hG: Continuous G) {B: ℝ}
    (hB: ∀ t, ‖G t‖ ≤ B) {w: ℂ} (hw: w.re < c) :
    Integrable λ t: ℝ ↦
      G t / (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)):= by
  have hδ : 0 < c - w.re:= by linarith
  have wc: 0 ≤ B:= (norm_nonneg _).trans (hB 0)
  have vu : Continuous λ t: ℝ ↦ G t / ((c: ℂ) + t * I - w) :=
    hG.div (by fun_prop) λ t ↦ veo t hw
  have:= vdY hc vu (B:= B / (c - w.re)) λ t ↦ by
    rw [norm_div]
    exact div_le_div₀ wc (hB t) hδ (vgn c t w)
  refine this.congr (Ww _ λ t ↦ ?_)
  simp only
  rw [div_div, mul_assoc]
lemma veR {x: ℝ} (hx: 0 < x) (c t: ℝ) :
    ‖(x: ℂ) ^ ((c: ℂ) + t * I)‖ = x ^ c:= by
  rw [Ze hx]; simp
lemma vdi {x: ℝ} (hx: 0 < x) (c: ℝ) :
    Continuous λ t: ℝ ↦ (x: ℂ) ^ ((c: ℂ) + t * I) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 hx.ne'))
lemma vcm {x c: ℝ} (hx: 0 < x) (hc: 0 < c) {w: ℂ} (hw: w.re < c) :
    Integrable λ t: ℝ ↦ (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)) :=
  vce hc (vdi hx c) (B:= x ^ c)
    (λ t ↦ (veR hx c t).le) hw
lemma vdK {x c: ℝ} (hx: 0 < x) (hc: 0 < c) :
    Integrable λ t: ℝ ↦ (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)) :=
  vdY hc (vdi hx c) (B:= x ^ c)
    (λ t ↦ (veR hx c t).le)
lemma vgR {a b D θ : ℝ} (ha: 0 < a) (hb: 0 < b) (hD: 0 < D)
    (o0: D ≤ a + b) (np: 0 ≤ θ) (no: θ ≤ 1) :
    1 / (a * b) ≤ (D / 2) ^ (-θ) * (a ^ (-(2 - θ)) + b ^ (-(2 - θ))):= by
  have key: ∀ a b: ℝ, 0 < a → 0 < b → a ≤ b → D ≤ a + b →
      1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)):= by
    intro a b ha hb a4 o0
    have hb2: D / 2 ≤ b:= by linarith
    have h1: b ^ (-θ) ≤ (D / 2) ^ (-θ) :=
      QJ (by positivity) hb2 (by linarith)
    have hp: (0: ℝ) ≤ 1 - θ := by linarith
    have dp: a ^ (1 - θ) ≤ b ^ (1 - θ):= Q7 ha.le a4 hp
    have hA: a ^ (-(2 - θ)) = (a * a ^ (1 - θ))⁻¹ := by
      rw [Z0 ha.le, show 2 - θ = 1 + (1 - θ) by ring, Zf ha, ZG]
    have hB: b ^ (-θ) = b ^ (1 - θ) / b:= by
      rw [Z0 hb.le, show θ = 1 - (1 - θ) by ring, Real.rpow_sub hb, ZG]
      field_simp
      rw [show 1 - (1 - (1 - θ)) = 1 - θ by ring]
    have b92: 0 < a ^ (1 - θ):= Qv ha _
    have b91: 0 < b ^ (1 - θ):= Qv hb _
    calc 1 / (a * b) ≤ b ^ (-θ) * a ^ (-(2 - θ)):= by
          rw [hA, hB, div_le_iff₀ (by positivity)]
          field_simp
          exact dp
      _ ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)):= by
          gcongr
  have q6: 0 ≤ a ^ (-(2 - θ)):= Ql ha.le _
  have wc: 0 ≤ b ^ (-(2 - θ)):= Ql hb.le _
  have dt: 0 ≤ (D / 2) ^ (-θ):= Ql (by positivity) _
  rcases Zo a b with h | h
  · calc 1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)):= key a b ha hb h o0
      _ ≤ _:= by gcongr; linarith
  · calc 1 / (a * b) = 1 / (b * a):= by rw [mul_comm]
      _ ≤ (D / 2) ^ (-θ) * b ^ (-(2 - θ)):= key b a hb ha h (by linarith)
      _ ≤ _:= by gcongr; linarith
lemma viP {c δ : ℝ} (t: ℝ) {w: ℂ} (hw: w.re ≤ c - δ) :
    min δ 1 / 2 * (1 + |t - w.im|) ≤ ‖(c: ℂ) + t * I - w‖ := by
  have h1:= vgn c t w
  have h2:= vgf c t w
  have h3: min δ 1 ≤ δ := ZU _ _
  have h4: min δ 1 ≤ 1:= ZK _ _
  have h5:= Z7 (t - w.im)
  nlinarith
lemma vhO {c: ℝ} (hc: 0 ≤ c) (t: ℝ) :
    1 / 2 * (1 + |t|) ≤ ‖(c: ℂ) + t * I + 1‖ := by
  have h1:= vdG hc t
  have h2: |t| ≤ ‖(c: ℂ) + t * I + 1‖ := by
    rw [vfG]; exact vgU _ t
  linarith
lemma vbj {r: ℝ} (hr: 1 < r) (v: ℝ) :
    Integrable λ t: ℝ ↦ (1 + |t - v|) ^ (-r):= by
  have h:= integrable_one_add_norm (E:= ℝ) (μ := volume) (r:= r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_right v
lemma vdz (r v: ℝ) :
    ∫ t: ℝ, (1 + |t - v|) ^ (-r) = ∫ t: ℝ, (1 + |t|) ^ (-r) :=
  integral_sub_right_eq_self (λ t: ℝ ↦ (1 + |t|) ^ (-r)) v
theorem veZ {δ θ : ℝ} (hδ : 0 < δ) (np: 0 ≤ θ) (no: θ < 1) :
    ∃ K: ℝ, 0 ≤ K ∧ ∀ x c: ℝ, 0 < x → 0 < c → ∀ w: ℂ, w.re ≤ c - δ →
      Integrable (λ t: ℝ ↦ (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I + 1))) ∧
      ∫ t: ℝ, ‖(x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I + 1))‖
        ≤ K * x ^ c * (1 + ‖w‖) ^ (-θ):= by
  set r: ℝ := 2 - θ with gv
  have hr: 1 < r:= by rw [gv]; linarith
  set m: ℝ := min δ 1 / 2 with tf
  have hm: 0 < m:= by rw [tf]; exact half_pos (XH hδ ZX)
  set J: ℝ := ∫ t: ℝ, (1 + |t|) ^ (-r) with hJ
  have hJ0: 0 ≤ J:= Z1 λ t ↦ Ql (by positivity) _
  set A: ℝ := m ^ (-r) + (1 / 2: ℝ) ^ (-r) with hA
  have q6: 0 ≤ A:= by positivity
  refine ⟨(6⁻¹ : ℝ) ^ (-θ) * A * J, by positivity, ?_⟩
  intro x c hx hc w hw
  have hwc: w.re < c:= by linarith
  set D: ℝ := max 1 ‖w + 1‖ with b69
  have hD: 0 < D:= Qf ZX (Qh _ _)
  set C: ℝ := x ^ c * (D / 2) ^ (-θ) with hC
  have wa: 0 ≤ C:= by positivity
  set h: ℝ → ℝ := λ t ↦ C * (m ^ (-r) * (1 + |t - w.im|) ^ (-r) +
    (1 / 2: ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r)) with hh
  have hint: Integrable h :=
    (((vbj hr w.im).const_mul _).add
      ((vbj hr 0).const_mul _)).const_mul _
  have dh: ∀ t: ℝ, ‖(x: ℂ) ^ ((c: ℂ) + t * I) /
      (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I + 1))‖ ≤ h t:= by
    intro t
    set a:= ‖(c: ℂ) + t * I - w‖
    set b:= ‖(c: ℂ) + t * I + 1‖
    have ha: 0 < a:= Qj.2 (veo t hwc)
    have hb: 0 < b:= Qj.2 (vbe hc t)
    have a85: D ≤ a + b:= by
      refine max_le (by have:= vdG hc.le t; linarith) ?_
      have: w + 1 = ((c: ℂ) + t * I + 1) - ((c: ℂ) + t * I - w):= by ring
      rw [this]
      exact (ZB _ _).trans (by linarith)
    have o0:= vgR ha hb hD a85 np no.le
    have hal: a ^ (-r) ≤ m ^ (-r) * (1 + |t - w.im|) ^ (-r):= by
      rw [← QM hm.le (by positivity)]
      exact QJ (by positivity) (viP t hw) (by linarith)
    have hbl: b ^ (-r) ≤ (1 / 2: ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r):= by
      rw [← QM (by norm_num) (by positivity), sub_zero]
      exact QJ (by positivity) (vhO hc.le t) (by linarith)
    rw [norm_div, veR hx, norm_mul, Xd]
    simp only [hh, hC]
    rw [mul_assoc]
    gcongr
    refine o0.trans ?_
    rw [gv] at hal hbl
    gcongr
  refine ⟨?_, ?_⟩
  · refine hint.mono' ?_ (Ww _ dh)
    exact ((vdi hx c).div (by fun_prop) λ t ↦
      QL (veo t hwc) (vbe hc t)).aestronglyMeasurable
  · calc _ ≤ ∫ t, h t:= integral_mono_of_nonneg (Ww _ λ t ↦ norm_nonneg _) hint
          (Ww _ dh)
      _ = C * A * J:= by
          simp only [hh]
          rw [integral_const_mul, integral_add ((vbj hr w.im).const_mul _)
            ((vbj hr 0).const_mul _), integral_const_mul,
            integral_const_mul, vdz, vdz]
          rw [hA]; ring
      _ ≤ _:= by
          rw [hC]
          have i4: (1 + ‖w‖) / 6 ≤ D / 2:= by
            have: ‖w‖ ≤ ‖w + 1‖ + 1:= by
              have:= ZB (w + 1) 1; simpa using this
            have h1: ‖w + 1‖ ≤ D:= Qo _ _
            have h2: (1: ℝ) ≤ D:= Qh _ _
            linarith
          have hθ' : (D / 2) ^ (-θ) ≤ (6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ):= by
            rw [← QM (by norm_num) (by positivity)]
            exact QJ (by positivity) (by linarith) (by linarith)
          calc x ^ c * (D / 2) ^ (-θ) * A * J
              ≤ x ^ c * ((6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ)) * A * J:= by gcongr
            _ = _:= by ring
end Erdos985.Analytic.PerronAux
end
section
open Complex MeasureTheory Set
namespace Erdos985.Analytic
open PerronAux
theorem viI (y c: ℝ) (hy: 0 < y) (hc: 0 < c) :
    (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ,
      (y: ℂ) ^ ((c: ℂ) + t * I) / (((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y): ℝ) :=
  PerronKernel.vfl y c hy hc
theorem veO (x c: ℝ) (hx: 1 ≤ x) (hc: 0 < c) (w: ℂ) (hw: w.re < c)
    (k6: w ≠ 0) (i4: w ≠ -1) :
    (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ,
      (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))
      = (x: ℂ) ^ w / (w * (w + 1)) - 1 / w + (x: ℂ) ^ (-1: ℂ) / (1 + w) :=
  PerronKernel.vgY x c hx hc w hw k6 i4
theorem veJ (x c: ℝ) (hx: 1 ≤ x) (hc: 0 < c) (w: ℂ) (hw: w = 0) :
    (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ,
      (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))
      = (Real.log x: ℂ) - 1 + (x: ℂ) ^ (-1: ℂ):= by
  subst hw
  have a2: 0 < x:= by linarith
  have key:= vhA (c:= c) a2 (-1) 0 (-1) 0 1 0 0 1
    (by simp) (by simpa using hc) (by simpa using hc)
    (by simpa using hc) (by simpa using (show 0 < c + 1 by linarith))
    (λ _ ↦ by ring) (F:= λ s ↦ 1 / ((s - 0) * s * (s + 1)))
    (λ   t ↦  by
      have h0:= veC hc t
      have h1:= vbe hc t
      simp only [add_zero, sub_zero]
      field_simp
      ring)
    (vce hc (G:= λ _ ↦ (1: ℂ)) Qd (B:= 1)
      (λ _ ↦ by simp) (w:= 0) (by simpa using hc))
  simp only [mul_one_div] at key
  rw [key, prof, Q4 (show x⁻¹ ∈ Ioc (0: ℝ) 1 from
    ⟨Wm.2 a2, inv_le_one_of_one_le₀ hx⟩), cpow_neg_one, XK]
  push_cast
  simp only [cpow_one, cpow_zero]
  ring
theorem vga (x c: ℝ) (hx: 1 ≤ x) (hc: 0 < c) (w: ℂ) (hw: w = -1) :
    (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ,
      (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1))
      = 1 - (x: ℂ) ^ (-1: ℂ) - (x: ℂ) ^ (-1: ℂ) * (Real.log x: ℂ):= by
  subst hw
  have a2: 0 < x:= by linarith
  have key:= vhA (c:= c) a2 1 1 1 (-1) 0 0 1 0
    (by simp) (by simpa using (show 0 < c + 1 by linarith)) (by simpa using hc)
    (by simpa using (show 0 < c + 1 by linarith)) (by simpa using hc)
    (λ _ ↦ by ring) (F:= λ s ↦ 1 / ((s - -1) * s * (s + 1)))
    (λ   t ↦  by
      have h0:= veC hc t
      have h1:= vbe hc t
      simp only [add_zero, X1]
      field_simp
      ring)
    (vce hc (G:= λ _ ↦ (1: ℂ)) Qd (B:= 1)
      (λ _ ↦ by simp) (w:= -1) (by simp; linarith))
  simp only [mul_one_div] at key
  rw [key, prof, Q4 (show x⁻¹ ∈ Ioc (0: ℝ) 1 from
    ⟨Wm.2 a2, inv_le_one_of_one_le₀ hx⟩), cpow_neg_one, XK]
  push_cast
  simp only [cpow_one, cpow_zero]
  ring
theorem vdy (x c: ℝ) (hx: 0 < x) (hc: 0 < c) (w: ℂ) (hw: w.re < c) :
    Integrable λ t: ℝ ↦ (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I) * ((c: ℂ) + t * I + 1)) :=
  vcm hx hc hw
theorem vcQ {δ θ : ℝ} (hδ : 0 < δ) (np: 0 ≤ θ) (no: θ < 1) :
    ∃ K: ℝ, 0 ≤ K ∧ ∀ x c: ℝ, 0 < x → 0 < c → ∀ w: ℂ, w.re ≤ c - δ →
      Integrable (λ t: ℝ ↦ (x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I + 1))) ∧
      ∫ t: ℝ, ‖(x: ℂ) ^ ((c: ℂ) + t * I) /
        (((c: ℂ) + t * I - w) * ((c: ℂ) + t * I + 1))‖
        ≤ K * x ^ c * (1 + ‖w‖) ^ (-θ) :=
  veZ hδ np no
end Erdos985.Analytic
end
section
open Real Filter Topology
namespace Erdos985.Analytic.DigammaAux
lemma vhc {a: ℝ} (ha: 0 < a) :
    log (1 + a⁻¹) ≤ 1 / (2 * a) + 1 / (2 * (a + 1)):= by
  set y: ℝ := 1 / (2 * a + 1) with hy
  have r3: 0 < y:= by positivity
  have nq: y < 1:= by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2: y ^ 2 < 1:= by nlinarith
  have hg: HasSum (λ k: ℕ ↦ 2 * y * (y ^ 2) ^ k) (2 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 * y)
  have a4:= hasSum_le (λ k: ℕ ↦ ?_) (hasSum_log_one_add_inv ha) hg
  · refine a4.trans (QA ?_)
    have h2a: (2 * a + 1) ≠ 0:= by positivity
    have e1: 1 - y ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2:= by
      rw [hy]; field_simp; ring
    rw [e1, hy]
    field_simp
    ring
  · rw [← hy, pow_succ, ← pow_mul]
    have h1: (1: ℝ) / (2 * k + 1) ≤ 1:= by
      rw [Zi (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    have h2: 0 ≤ y ^ (2 * k) * y:= by positivity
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
lemma vco (m: ℝ) (hm: 0 < m) :
    Real.log (m + 1) ≤ Real.log m + (1 / (2 * m) + 1 / (2 * (m + 1))):= by
  have h:= Erdos985.Analytic.DigammaAux.vhc hm
  have e: Real.log (m + 1) = Real.log m + Real.log (1 + m⁻¹):= by
    rw [← Qu hm.ne' (by positivity)]
    congr 1
    field_simp
  linarith
lemma viH :
    Real.log 2 ≤ 0.6931471808 ∧ Real.log 3 ≤ 1.098749 ∧ Real.log 5 ≤ 1.609512 ∧
    Real.log 7 ≤ 1.945980 ∧ Real.log 11 ≤ 2.398001 ∧ Real.log 13 ≤ 2.565052 ∧
    Real.log 17 ≤ 2.833350 ∧ Real.log 19 ≤ 2.944613:= by
  have p2:= Zd.le
  have p3: 2 * Real.log 3 ≤ 3 * Real.log 2 + (1 / (2 * 8) + 1 / (2 * (8 + 1))):= by
    have h:= vco 8 (by norm_num)
    have e1: Real.log (8 + 1) = 2 * Real.log 3:= by
      rw [show (8: ℝ) + 1 = 3 ^ 2 by norm_num, Qn]; norm_num
    have e2: Real.log 8 = 3 * Real.log 2:= by
      rw [show (8: ℝ) = 2^3 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p5: 2 * Real.log 5 ≤ 3 * Real.log 2 + Real.log 3 + (1 / (2 * 24) + 1 / (2 * (24 + 1))):= by
    have h:= vco 24 (by norm_num)
    have e1: Real.log (24 + 1) = 2 * Real.log 5:= by
      rw [show (24: ℝ) + 1 = 5 ^ 2 by norm_num, Qn]; norm_num
    have e2: Real.log 24 = 3 * Real.log 2 + Real.log 3:= by
      rw [show (24: ℝ) = 2^3 * 3 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p7: 2 * Real.log 7 ≤ 4 * Real.log 2 + Real.log 3 + (1 / (2 * 48) + 1 / (2 * (48 + 1))):= by
    have h:= vco 48 (by norm_num)
    have e1: Real.log (48 + 1) = 2 * Real.log 7:= by
      rw [show (48: ℝ) + 1 = 7 ^ 2 by norm_num, Qn]; norm_num
    have e2: Real.log 48 = 4 * Real.log 2 + Real.log 3:= by
      rw [show (48: ℝ) = 2^4 * 3 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p11: 2 * Real.log 11 ≤ 3 * Real.log 2 + Real.log 3 + Real.log 5 + (1 / (2 * 120) + 1 / (2 * (120 + 1))):= by
    have h:= vco 120 (by norm_num)
    have e1: Real.log (120 + 1) = 2 * Real.log 11:= by
      rw [show (120: ℝ) + 1 = 11 ^ 2 by norm_num, Qn]; norm_num
    have e2: Real.log 120 = 3 * Real.log 2 + Real.log 3 + Real.log 5:= by
      rw [show (120: ℝ) = 2^3 * 3 * 5 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p13: 2 * Real.log 13 ≤ 3 * Real.log 2 + Real.log 3 + Real.log 7 + (1 / (2 * 168) + 1 / (2 * (168 + 1))):= by
    have h:= vco 168 (by norm_num)
    have e1: Real.log (168 + 1) = 2 * Real.log 13:= by
      rw [show (168: ℝ) + 1 = 13 ^ 2 by norm_num, Qn]; norm_num
    have e2: Real.log 168 = 3 * Real.log 2 + Real.log 3 + Real.log 7:= by
      rw [show (168: ℝ) = 2^3 * 3 * 7 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p17: 2 * Real.log 17 ≤ 5 * Real.log 2 + 2 * Real.log 3 + (1 / (2 * 288) + 1 / (2 * (288 + 1))):= by
    have h:= vco 288 (by norm_num)
    have e1: Real.log (288 + 1) = 2 * Real.log 17:= by
      rw [show (288: ℝ) + 1 = 17 ^ 2 by norm_num, Qn]; norm_num
    have e2: Real.log 288 = 5 * Real.log 2 + 2 * Real.log 3:= by
      rw [show (288: ℝ) = 2^5 * 3^2 by norm_num]; simp [Qu, Qn]
    rw [e1, e2] at h; exact h
  have p19: 2 * Real.log 19 ≤ 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + (1 / (2 * 360) + 1 / (2 * (360 + 1))):= by
    have h:= vco 360 (by norm_num)
    have e1: Real.log (360 + 1) = 2 * Real.log 19:= by
      rw [show (360: ℝ) + 1 = 19 ^ 2 by norm_num, Qn]; norm_num
    have e2: Real.log 360 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5:= by
      rw [show (360: ℝ) = 2^3 * 3^2 * 5 by norm_num]; simp [Qu, Qn]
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
variable {N: ℕ} [NeZero N]
noncomputable def vbK (χ : DirichletCharacter ℂ N): ℕ := if χ.Even then 0 else 1
noncomputable def vaR (χ : DirichletCharacter ℂ N) (s: ℂ): ℂ :=
  -(1 / 2) * (Real.log Real.pi: ℂ) + (1 / 2) * digamma ((s + vbK χ) / 2)
noncomputable def vbi (χ : DirichletCharacter ℂ N) (x: ℕ): ℂ :=
  (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ,
    (vaR χ (2 + t * I) - vaR χ 2) * (x: ℂ) ^ ((2: ℂ) + t * I)
      / (((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1))
noncomputable def vcY (x: ℕ) (ρ : ℂ): ℂ :=
  (1 - 1 / (x: ℂ)) / (2 - ρ)
    - ((x: ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ + (x: ℂ) ^ (-1: ℂ) / (1 + ρ))
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.StepAAux
open Complex
theorem vfz {w: ℂ} (hw: 0 < w.re) :
    HasDerivAt Gamma (Gamma w * digamma w) w:= by
  have hd: DifferentiableAt ℂ Gamma w:= differentiableAt_Gamma w λ m h ↦ by
    rw [h] at hw; simp at hw; linarith [(Qi m: (0: ℝ) ≤ m)]
  convert hd.hasDerivAt using 1
  all_goals try with_reducible_and_instances rfl
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero_of_re_pos hw)]
theorem hasDerivAt_Gammaℝ {w: ℂ} (hw: 0 < w.re) :
    HasDerivAt Gammaℝ (Gammaℝ w * (-(1 / 2) * (Real.log Real.pi: ℂ)
      + (1 / 2) * digamma (w / 2))) w:= by
  have h1: HasDerivAt (λ z: ℂ ↦ -z / 2) (-1 / 2) w:= by
    simpa using ((hasDerivAt_id w).neg.div_const 2)
  have h2:= h1.const_cpow (c:= (Real.pi: ℂ)) (Or.inl (by exact_mod_cast Xn))
  have h3: HasDerivAt (λ z: ℂ ↦ z / 2) (1 / 2) w:= by
    simpa using (hasDerivAt_id w).div_const 2
  have rs: 0 < (w / 2).re:= by simp; linarith
  have h4:= (vfz rs).comp w h3
  have h5:= h2.mul h4
  have b2: Complex.log (Real.pi: ℂ) = (Real.log Real.pi: ℂ) :=
    (ofReal_log Zq.le).symm
  convert h5 using 1
  all_goals try with_reducible_and_instances rfl
  · rfl
  · rw [b2, Gammaℝ_def]; simp only [Function.comp_apply]; ring
variable {N: ℕ}
end Erdos985.Analytic.StepAAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N: ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.XiOrderAux
open Real
def vaq (F: ℂ → ℂ): Prop :=
  ∃ K a b: ℝ, 0 ≤ a ∧ 3 ≤ b ∧ ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))
lemma vcD {u: ℝ} (hu: 3 ≤ u): 1 ≤ log u:= by
  have h3: exp 1 < 3:= Qf exp_one_lt_d9 (by norm_num)
  rw [le_log_iff_exp_le (by linarith)]
  linarith
lemma vhN {u v: ℝ} (hu: 1 ≤ u) (nr: u ≤ v): u * log u ≤ v * log v :=
  Qw nr (Qk (by linarith) nr) (Qs hu) (by linarith)
lemma viu {a a' b b' y y' : ℝ} (ha: 0 ≤ a) (od: a ≤ a') (hb: 3 ≤ b) (hy: 0 ≤ y)
    (a4: y + b ≤ y' + b') :
    a * ((y + b) * log (y + b)) ≤ a' * ((y' + b') * log (y' + b')):= by
  have h1: 1 ≤ log (y + b):= vcD (by linarith)
  have h2: (y + b) * log (y + b) ≤ (y' + b') * log (y' + b') :=
    vhN (by linarith) a4
  have h3: 0 ≤ (y' + b') * log (y' + b'):= by nlinarith
  exact Qw od h2 (by nlinarith) (ha.trans od)
lemma vaq.vgA {F: ℂ → ℂ} {K a b: ℝ}
    (h: ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))): 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (QF _)
lemma vaq.mono {F: ℂ → ℂ} {K a b: ℝ} (ha: 0 ≤ a) (hb: 3 ≤ b)
    (h: ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))) {a' b' : ℝ} (od: a ≤ a')
    (ob: b ≤ b'): ∀ s, ‖F s‖ ≤ K * exp (a' * ((‖s‖ + b') * log (‖s‖ + b'))):= by
  intro s
  refine (h s).trans (Qa ?_ (vaq.vgA h))
  exact Qq.2 (viu ha od hb (norm_nonneg _) (by linarith))
lemma vaq.congr {F G: ℂ → ℂ} (hF: vaq F) (h: ∀ s, F s = G s): vaq G:= by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  exact ⟨K, a, b, ha, hb, λ s ↦ h s ▸ hK s⟩
lemma vaq.const (c: ℂ): vaq (λ _ ↦ c) :=
  ⟨‖c‖, 0, 3, le_rfl, le_rfl, λ s ↦ by simp⟩
lemma vaq.add {F G: ℂ → ℂ} (hF: vaq F) (hG: vaq G) :
    vaq (λ s ↦ F s + G s):= by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', bw, bv, of⟩ := hG
  refine ⟨K + K', max a a', max b b', QV ha, QV hb, λ s ↦ ?_⟩
  have h1:= vaq.mono ha hb hK (Qh a a') (Qh b b') s
  have h2:= vaq.mono bw bv of (Qo a a') (Qo b b') s
  calc ‖F s + G s‖ ≤ ‖F s‖ + ‖G s‖ := Xt _ _
    _ ≤ _:= by rw [add_mul]; exact Q6 h1 h2
lemma vaq.mul {F G: ℂ → ℂ} (hF: vaq F) (hG: vaq G) :
    vaq (λ s ↦ F s * G s):= by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', bw, bv, of⟩ := hG
  refine ⟨K * K', a + a', max b b', add_nonneg ha bw, QV hb, λ s ↦ ?_⟩
  have h1:= vaq.mono ha hb hK le_rfl (Qh b b') s
  have h2:= vaq.mono bw bv of le_rfl (Qo b b') s
  rw [norm_mul]
  calc ‖F s‖ * ‖G s‖ ≤ _:= Qw h1 h2 (norm_nonneg _)
        (Qm (vaq.vgA hK) (QF _).le)
    _ = _:= by rw [add_mul a a', exp_add]; ring
lemma vaq.comp {F: ℂ → ℂ} (hF: vaq F) {g: ℂ → ℂ} {d: ℝ} (hd: 0 ≤ d)
    (hg: ∀ s, ‖g s‖ ≤ ‖s‖ + d): vaq (λ s ↦ F (g s)):= by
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
lemma vdL {y: ℝ} (hy: 0 < y) (m: ℕ): exp (-y) ≤ m ! * y⁻¹ ^ m:= by
  have h:= X9 (x:= y) (hx:= hy.le) (n:= m)
  have a0: 0 < y ^ m / m ! := by positivity
  rw [exp_neg]
  calc (exp y)⁻¹ ≤ (y ^ m / m !)⁻¹ := inv_anti₀ a0 h
    _ = m ! * y⁻¹ ^ m:= by rw [inv_div, inv_pow, div_eq_mul_inv]
noncomputable def vei: ℝ → ℝ :=
  (Ioc 0 1).indicator (λ _ ↦ (1: ℝ)) + (Ioi 1).indicator (λ t ↦ t ^ (-2: ℝ))
lemma vgO: IntegrableOn vei (Ioi 0):= by
  have h1: Integrable ((Ioc (0: ℝ) 1).indicator (λ _ ↦ (1: ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have h2: Integrable ((Ioi (1: ℝ)).indicator (λ t: ℝ ↦ t ^ (-2: ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  exact (h1.add h2).integrableOn
lemma via (P: WeakFEPair ℂ) {p C: ℝ} (hp: 0 < p) (hC: 0 ≤ C)
    (hf: ∀ t: ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg: ∀ t: ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s: ℂ) (m: ℕ) (hm: ‖s‖ + P.k + 1 ≤ m) (t: ℝ) (ht: 0 < t) :
    ‖(t: ℂ) ^ (s - 1) • P.f_modif t‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * vei t:= by
  have av: |s.re| ≤ ‖s‖ := Zm s
  have hk:= P.hk
  have hA: 0 ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m:= by positivity
  rw [norm_smul, Ze ht, Complex.sub_re, Complex.one_re]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  ·
    have t2: vei t = 1:= by
      simp [vei, indicator, ht, h1.le, not_lt.2 h1.le]
    rw [t2, mul_one]
    have tz: P.f_modif t = (P.ε * ((1 / t) ^ P.k: ℝ)) • (P.g (1 / t) - P.g₀):= by
      have hfe:= P.h_feq (1 / t) (by simpa using ht)
      rw [one_div_one_div] at hfe
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator, mem_Ioi, mem_Ioo, ht, h1,
        and_self, ite_true, not_lt.2 h1.le, ite_false, zero_add, hfe, smul_sub]
      congr 2
      rw [one_div, inv_rpow ht.le, Z0 ht.le]
    have h1t: 1 < 1 / t:= by rw [lt_one_div ZX ht, div_one]; exact h1
    rw [tz, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Q5 (by positivity)]
    have hgb:= hg (1 / t) h1t
    have he:= vdL (show 0 < p * (1 / t) by positivity) m
    rw [Wk] at hgb
    have zj: t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m) ≤ 1:= by
      rw [one_div, inv_inv, inv_rpow ht.le, ← Z0 ht.le, ← rpow_natCast,
        ← Zf ht, ← Zf ht]
      apply rpow_le_one ht.le h1.le
      have:= neg_abs_le s.re
      linarith
    calc t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * ‖P.g (1 / t) - P.g₀‖)
        ≤ t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * (C * (m ! * (p * (1 / t))⁻¹ ^ m))):= by
          gcongr
          exact hgb.trans (Qa he hC)
      _ = C * ‖P.ε‖ * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m)):= by
          rw [Wl, mul_pow]; ring
      _ ≤ C * ‖P.ε‖ * m ! * p⁻¹ ^ m * 1:= by gcongr
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m:= by
          rw [mul_one]; gcongr; exact Qo _ _
  · have h0: P.f_modif 1 = 0:= by simp [WeakFEPair.f_modif]
    rw [h0, norm_zero, mul_zero]
    exact Qm hA (by simp [vei])
  ·
    have t2: vei t = t ^ (-2: ℝ):= by
      simp [vei, indicator, h1, not_le.2 h1]
    rw [t2]
    have tz: P.f_modif t = P.f t - P.f₀ := by
      simp [WeakFEPair.f_modif, indicator, h1, not_lt.2 h1.le]
    rw [tz]
    have he:= vdL (show 0 < p * t by positivity) m
    have hfb:= hf t h1
    rw [Wk] at hfb
    have i5: 0 < t:= ht
    have zj: t ^ (s.re - 1) * t⁻¹ ^ m ≤ t ^ (-2: ℝ):= by
      rw [inv_pow, ← rpow_natCast, ← Z0 ht.le, ← Zf ht]
      apply Za h1.le
      have:= le_abs_self s.re
      linarith
    calc t ^ (s.re - 1) * ‖P.f t - P.f₀‖
        ≤ t ^ (s.re - 1) * (C * (m ! * (p * t)⁻¹ ^ m)):= by
          gcongr
          exact hfb.trans (Qa he hC)
      _ = C * 1 * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * t⁻¹ ^ m):= by
          rw [Wl, mul_pow]; ring
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * t ^ (-2: ℝ):= by
          gcongr
          exact Qh _ _
lemma viS (P: WeakFEPair ℂ) {p C: ℝ} (hp: 0 < p) (hC: 0 ≤ C)
    (hf: ∀ t: ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg: ∀ t: ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s: ℂ) (m: ℕ) (hm: ‖s‖ + P.k + 1 ≤ m) :
    ‖P.Λ₀ s‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * ∫ t in Ioi 0, vei t:= by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (vgO.const_mul _) ?_
  exact X8 measurableSet_Ioi
    (λ t ht ↦ via P hp hC hf hg s m hm t ht)
theorem vhW (P: WeakFEPair ℂ) {p C: ℝ} (hp: 0 < p) (hC: 0 ≤ C)
    (hf: ∀ t: ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg: ∀ t: ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t)): vaq P.Λ₀ := by
  set I0:= ∫ t in Ioi 0, vei t
  set Q:= max 1 p⁻¹
  have hQ: 1 ≤ Q:= Qh _ _
  have hk:= P.hk
  set b:= P.k + 5
  refine ⟨C * max 1 ‖P.ε‖ * I0, 1 + log Q, b, by linarith [Qs hQ], by linarith,
    λ s ↦ ?_⟩
  set m:= ⌈‖s‖ + P.k + 1⌉₊
  have hm: ‖s‖ + P.k + 1 ≤ m:= Nat.le_ceil _
  have bk : (m: ℝ) ≤ ‖s‖ + b:= by
    have:= Nat.ceil_lt_add_one (show 0 ≤ ‖s‖ + P.k + 1 by positivity)
    linarith
  have bj: (1: ℝ) ≤ m:= by linarith [norm_nonneg s]
  have hI0: 0 ≤ I0:= setIntegral_nonneg measurableSet_Ioi (λ t _ ↦ by
    simp only [vei, Pi.add_apply]
    exact add_nonneg (indicator_nonneg (λ _ _ ↦ zero_le_one) _)
      (indicator_nonneg (λ t ht ↦ Ql (Qg (X3 zero_lt_one ht)) _) _))
  refine (viS P hp hC hf hg s m hm).trans ?_
  have f3:   (m ! : ℝ) * p⁻¹ ^ m ≤ exp ((1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b))):= by
    have h1: (m ! : ℝ) * p⁻¹ ^ m ≤ ((m: ℝ) * Q) ^ m:= by
      rw [mul_pow]
      gcongr
      · exact_mod_cast Nat.factorial_le_pow m
      · exact Qo _ _
    have h2: ((m: ℝ) * Q) ^ m = exp (m * log (m * Q)):= by
      rw [← Qn, exp_log (by positivity)]
    have hL: 1 ≤ log (‖s‖ + b):= vcD (by linarith [norm_nonneg s])
    have yf: 0 ≤ log Q:= Qs hQ
    have h3: (m: ℝ) * log (m * Q) ≤ (1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b)):= by
      rw [log_mul (by positivity) (by positivity)]
      have e1: (m: ℝ) * log m ≤ (‖s‖ + b) * log (‖s‖ + b):= vhN bj bk
      have e2: (m: ℝ) * log Q ≤ (‖s‖ + b) * log (‖s‖ + b) * log Q:= by
        have: (m: ℝ) ≤ (‖s‖ + b) * log (‖s‖ + b):= by nlinarith
        exact Qb this yf
      nlinarith
    rw [h2] at h1
    exact h1.trans (Qq.2 h3)
  have hE: 0 ≤ C * max 1 ‖P.ε‖ := by positivity
  calc C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * I0 = C * max 1 ‖P.ε‖ * I0 * (m ! * p⁻¹ ^ m):= by ring
    _ ≤ _:= by gcongr
end Erdos985.Analytic.XiOrderAux
end
section
namespace Erdos985.Analytic.XiOrderAux
open Real Set Filter Asymptotics HurwitzZeta
lemma veK {F: ℝ → ℝ} (hc: ContinuousOn F (Ioi 0)) {p: ℝ} (hp: 0 ≤ p)
    (h: F =O[atTop] λ x ↦ exp (-p * x)) :
    ∃ C, 0 ≤ C ∧ ∀ t, 1 < t → |F t| ≤ C * exp (-p * t):= by
  obtain ⟨c, uu⟩ := h.bound
  obtain ⟨T, hT⟩ := eventually_atTop.1 uu
  set T' := max T 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a:= (1: ℝ)) (b:= T')).exists_bound_of_continuousOn
    (hc.mono (λ x hx ↦ Qf zero_lt_one hx.1))
  refine ⟨max (max c 0) (max M 0 * exp (p * T')), by positivity, λ t ht ↦ ?_⟩
  rcases Zo T' t with h1 | h1
  · have:= hT t ((Qh _ _).trans h1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Zj (QF _)] at this
    refine this.trans (Qb ?_ (QF _).le)
    exact (Qh _ _).trans (Qh _ _)
  · have h2:= hM t ⟨ht.le, h1⟩
    rw [Real.norm_eq_abs] at h2
    calc |F t| ≤ max M 0:= h2.trans (Qh _ _)
      _ ≤ max M 0 * (exp (p * T') * exp (-p * t)):= by
          refine ZO (Qo _ _) ?_
          rw [← exp_add, one_le_exp_iff]
          nlinarith
      _ = (max M 0 * exp (p * T')) * exp (-p * t):= by ring
      _ ≤ _:= Qb (Qo _ _) (QF _).le
lemma vir {f g: ℝ → ℝ} {p₁ p₂ C₁ C₂ : ℝ} (ny : 0 < p₁) (nx : 0 < p₂)
    (jn : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hf: ∀ t, 1 < t → f t ≤ C₁ * exp (-p₁ * t)) (hg: ∀ t, 1 < t → g t ≤ C₂ * exp (-p₂ * t)) :
    ∃ p C, 0 < p ∧ 0 ≤ C ∧ (∀ t, 1 < t → f t ≤ C * exp (-p * t)) ∧
      (∀ t, 1 < t → g t ≤ C * exp (-p * t)):= by
  refine ⟨min p₁ p₂, max C₁ C₂, XH ny nx, QV jn, λ t ht ↦ ?_,
    λ t ht ↦ ?_⟩
  · refine (hf t ht).trans (Qw (Qh _ _) (Qq.2 ?_) (QF _).le
      (QV jn))
    nlinarith [ZU p₁ p₂]
  · refine (hg t ht).trans (Qw (Qo _ _) (Qq.2 ?_) (QF _).le
      (QV jn))
    nlinarith [ZK p₁ p₂]
lemma vif (a: UnitAddCircle): vaq (hurwitzEvenFEPair a).Λ₀ := by
  obtain ⟨p₁, ny, h₁⟩ := isBigO_atTop_evenKernel_sub a
  obtain ⟨p₂, nx, h₂⟩ := isBigO_atTop_cosKernel_sub a
  obtain ⟨C₁, jn, uw⟩ := veK
    ((continuousOn_evenKernel a).sub continuousOn_const) ny.le h₁
  obtain ⟨C₂, hC₂, uv⟩ := veK
    ((continuousOn_cosKernel a).sub continuousOn_const) nx.le h₂
  obtain ⟨p, C, hp, hC, hf, hg⟩ := vir ny nx jn hC₂ uw uv
  refine vhW _ hp hC (λ t ht ↦ ?_) (λ t ht ↦ ?_)
  · have: (hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀ =
        ((evenKernel a t - if a = 0 then 1 else 0: ℝ): ℂ):= by
      simp only [hurwitzEvenFEPair, Function.comp_apply]
      split_ifs <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hf t ht
  · have: (hurwitzEvenFEPair a).g t - (hurwitzEvenFEPair a).g₀ =
        ((cosKernel a t - 1: ℝ): ℂ):= by
      simp [hurwitzEvenFEPair]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hg t ht
lemma vdA (a: UnitAddCircle) :
    vaq (completedHurwitzZetaEven₀ a):= by
  refine (((vif a).comp (g:= λ s ↦ s / 2) le_rfl (λ s ↦ ?_)).mul
    (vaq.const (1 / 2))).congr (λ s ↦ ?_)
  · rw [norm_div, Complex.norm_two, add_zero]
    linarith [norm_nonneg s]
  · simp only [completedHurwitzZetaEven₀]; ring
end Erdos985.Analytic.XiOrderAux
end
section
open Complex
namespace Erdos985.Analytic
noncomputable def van (s: ℂ): ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1
theorem vbs: Differentiable ℂ van:= by
  unfold van
  have:= differentiable_completedZeta₀
  fun_prop
theorem vgV {s: ℂ} (r5: s ≠ 0) (u8: s ≠ 1) :
    van s = s * (s - 1) * completedRiemannZeta s:= by
  have h1: (1: ℂ) - s ≠ 0:= Qz.mpr (Ne.symm u8)
  have h2: s - 1 ≠ 0:= Qz.mpr u8
  rw [van, completedRiemannZeta_eq]
  field_simp
  ring
theorem vcj: van 0 = 1:= by simp [van]
open XiOrderAux in
theorem vgS {F: ℂ → ℂ} (hF: vaq F) :
    ∃ C: ℝ, ∀ s: ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)):= by
  obtain ⟨K, a, b, ha, hb, h⟩ := hF
  have hK: 0 ≤ K:= vaq.vgA h
  set lb:= Real.log b
  have hlb: 0 ≤ lb:= Qs (by linarith)
  set C₀ := a * (2 * lb + 1 + 2 * b)
  set D:= a * (b * (lb + 1))
  refine ⟨max (K * Real.exp D) C₀, λ s ↦ (h s).trans ?_⟩
  set u:= ‖s‖
  have hu: 0 ≤ u:= norm_nonneg s
  set ℓ := Real.log (u + 2)
  have hℓ2: (1 / 2: ℝ) ≤ ℓ := by
    have:= Z8
    have: Real.log 2 ≤ ℓ := Qk (by norm_num) (by linarith)
    linarith
  have hℓu: ℓ ≤ u + 1:= by
    have:= Q9 (show 0 < u + 2 by linarith); linarith
  have hL: 0 ≤ u * ℓ := by positivity
  have h1: Real.log (u + b) ≤ lb + ℓ := by
    rw [← Qu (by linarith) (by linarith)]
    exact Qk (by linarith) (by nlinarith)
  have h2: u ≤ 2 * (u * ℓ):= by nlinarith
  have key: a * ((u + b) * Real.log (u + b)) ≤ C₀ * (u * ℓ) + D:= by
    have e: (u + b) * Real.log (u + b) ≤ (2 * lb + 1 + 2 * b) * (u * ℓ) + b * (lb + 1):= by
      calc (u + b) * Real.log (u + b) ≤ (u + b) * (lb + ℓ) :=
            Qa h1 (by linarith)
        _ = lb * u + u * ℓ + b * lb + b * ℓ := by ring
        _ ≤ lb * (2 * (u * ℓ)) + u * ℓ + b * lb + b * (2 * (u * ℓ) + 1):= by
            gcongr; linarith
        _ = _:= by ring
    have:= Qa e ha
    simp only [C₀, D]; nlinarith
  calc K * Real.exp (a * ((u + b) * Real.log (u + b)))
      ≤ K * Real.exp (C₀ * (u * ℓ) + D):= by gcongr
    _ = K * Real.exp D * Real.exp (C₀ * (u * ℓ)):= by
        rw [Real.exp_add]; ring
    _ ≤ max (K * Real.exp D) C₀ * Real.exp (max (K * Real.exp D) C₀ * (u * ℓ)) :=
        Qw         (Qh          _ _)
          (Qq.mpr (Qb (Qo _ _) hL))
          (QF _).le (QV (by positivity))
    _ = _:= by ring_nf
theorem vek :
    ∃ C: ℝ, ∀ s: ℂ, ‖van s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)):= by
  open XiOrderAux in
  have hid: vaq (λ s: ℂ ↦ s):= by
    refine ⟨1, 1, 3, zero_le_one, le_rfl, λ s ↦ ?_⟩
    have h3: 1 ≤ Real.log (‖s‖ + 3):= vcD (by linarith [norm_nonneg s])
    have:= QN ‖s‖
    have: ‖s‖ ≤ (‖s‖ + 3) * Real.log (‖s‖ + 3):= by nlinarith [norm_nonneg s]
    have: Real.exp ‖s‖ ≤ Real.exp (1 * ((‖s‖ + 3) * Real.log (‖s‖ + 3))) :=
      Qq.mpr (by linarith)
    linarith
  open XiOrderAux in
  have h: vaq van :=
    (((hid.mul (hid.add (vaq.const (-1)))).mul
      (vdA 0)).add (vaq.const 1)).congr λ s ↦ by
        simp only [van, completedRiemannZeta₀]; ring
  exact vgS h
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.IdentityAux
open Complex MeasureTheory
theorem vgD {ι : Type*} [Countable ι] {F: ι → ℝ → ℂ} {f: ℝ → ℂ}
    (hf: AEStronglyMeasurable f) (q3: ∀ i, Integrable (F i))
    (w0: Summable λ i ↦ ∫ t, ‖F i t‖) (c4: ∀ t, HasSum (λ i ↦ F i t) (f t)) :
    Integrable f:= by
  refine ⟨hf, ?_⟩
  have h1: ∀ t, ‖f t‖ₑ ≤ ∑' i, ‖F i t‖ₑ := λ t ↦ by
    rw [← (c4 t).tsum_eq]; exact enorm_tsum_le_tsum_enorm
  unfold HasFiniteIntegral
  calc ∫⁻ t, ‖f t‖ₑ ≤ ∫⁻ t, ∑' i, ‖F i t‖ₑ := lintegral_mono h1
    _ = ∑' i, ∫⁻ t, ‖F i t‖ₑ := lintegral_tsum λ i ↦ (q3 i).1.enorm
    _ = ∑' i, ENNReal.ofReal (∫ t, ‖F i t‖):= by
        congr 1; funext i; rw [ofReal_integral_norm_eq_lintegral_enorm (q3 i)]
    _ = ENNReal.ofReal (∑' i, ∫ t, ‖F i t‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (λ i ↦ Z1 λ _ ↦ norm_nonneg _)
          w0).symm
    _ < ⊤ := ENNReal.ofReal_lt_top
variable {N: ℕ} [NeZero N]
end Erdos985.Analytic.IdentityAux
end
section
namespace Erdos985.Analytic.IdentityAux
open Complex MeasureTheory
noncomputable def kern (x t: ℝ): ℂ :=
  (x: ℂ) ^ ((2: ℂ) + t * I) / (((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1))
noncomputable def vcy (x: ℝ) (ρ : ℂ) (t: ℝ): ℂ :=
  (x: ℂ) ^ ((2: ℂ) + t * I) / (((2: ℂ) + t * I - ρ) * ((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1))
noncomputable def vbC (x: ℝ) (ρ : ℂ) (t: ℝ): ℂ :=
  (1 / ((2: ℂ) + t * I - ρ) - 1 / (2 - ρ)) * kern x t
lemma vgM (t: ℝ): (2: ℂ) + t * I ≠ 0:= λ h ↦ by
  have:= congrArg re h; simp at this
lemma ves (t: ℝ): (2: ℂ) + t * I + 1 ≠ 0:= λ h ↦ by
  have:= congrArg re h; simp at this; norm_num at this
lemma vfj {ρ : ℂ} (hρ : ρ.re < 2) (t: ℝ): (2: ℂ) + t * I - ρ ≠ 0:= λ h ↦ by
  have:= congrArg re h; simp at this; linarith
lemma vhD {ρ : ℂ} (hρ : ρ.re < 2): (2: ℂ) - ρ ≠ 0:= λ h ↦ by
  have:= congrArg re h; simp at this; linarith
lemma vhv (x: ℝ) (ρ : ℂ) (t: ℝ) :
    vbC x ρ t = vcy x ρ t - (1 / (2 - ρ)) * kern x t:= by
  unfold vbC vcy kern
  simp only [div_eq_mul_inv, Wl]
  ring
lemma vbQ {x: ℝ} (hx: 0 < x): Integrable (kern x):= by
  have:= PerronKernel.vhj 2 x QZ hx
  unfold PerronKernel.K at this
  simp only [ofReal_ofNat] at this
  exact this
lemma vdI {x: ℝ} (hx: 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (vcy x ρ):= by
  have:= vdy x 2 hx QZ ρ (by simpa using hρ)
  simp only [ofReal_ofNat] at this
  exact this
lemma veL {x: ℝ} (hx: 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (vbC x ρ):= by
  have: vbC x ρ = λ t ↦ vcy x ρ t - (1 / (2 - ρ)) * kern x t :=
    funext (vhv x ρ)
  rw [this]
  exact (vdI hx hρ).sub ((vbQ hx).const_mul _)
lemma vgI {x: ℝ} (hx: 1 ≤ x) :
    ∫ t, kern x t = 2 * Real.pi * (1 - 1 / (x: ℂ)):= by
  have h:= PerronKernel.vgL x 2 (by linarith) QZ
  simp only [ofReal_ofNat] at h
  rw [show (∫ t, kern x t) = _ from h, ite_eq_left_iff.2 (λ h ↦ absurd hx h)]
  push_cast
  ring
lemma vho (x: ℕ) (hx: 1 ≤ x) {ρ : ℂ} (hρ : ρ.re < 2) (k4: ρ ≠ 0)
    (da: ρ ≠ -1) :
    ∫ t, vbC (x: ℝ) ρ t = -(2 * Real.pi) * vcY x ρ := by
  have dc : (1: ℝ) ≤ x:= by exact_mod_cast hx
  have a2: (0: ℝ) < x:= by linarith
  have h:= veO (x: ℝ) 2 dc QZ ρ (by simpa using hρ) k4 da
  simp only [ofReal_ofNat, ofReal_natCast] at h
  have r6: (2 * (Real.pi: ℂ)) ≠ 0 :=
    QL Xs (ofReal_ne_zero.2 Zq.ne')
  have hR: ∫ t, vcy (x: ℝ) ρ t = 2 * Real.pi * ((x: ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ
      + (x: ℂ) ^ (-1: ℂ) / (1 + ρ)):= by
    rw [← h, ← mul_assoc, Z5 r6, one_mul]
    simp [vcy]
  have hK:= vgI dc
  simp_rw [vhv]
  rw [Wi (vdI a2 hρ) ((vbQ a2).const_mul _),
    integral_const_mul, hR, hK]
  simp only [ofReal_natCast]
  unfold vcY
  ring
lemma vhI {x: ℝ} {ρ : ℂ} (hρ : ρ.re < 2) (t: ℝ) :
    ‖vbC x ρ t‖ ≤
      ‖(x: ℂ) ^ ((2: ℂ) + t * I) / (((2: ℂ) + t * I - ρ) * ((2: ℂ) + t * I + 1))‖
        / ‖(2: ℂ) - ρ‖ := by
  have h0:= vgM t
  have h1:= ves t
  have h2:= vfj hρ t
  have h3:= vhD hρ
  have i8:  vbC x ρ t = ((2 - ((2: ℂ) + t * I)) / ((2: ℂ) + t * I)) *
      ((x: ℂ) ^ ((2: ℂ) + t * I) / (((2: ℂ) + t * I - ρ) * ((2: ℂ) + t * I + 1)))
        / (2 - ρ):= by
    unfold vbC kern
    field_simp
    ring
  rw [i8, norm_div, norm_mul]
  gcongr
  calc ‖(2 - ((2: ℂ) + t * I)) / ((2: ℂ) + t * I)‖ * _ ≤ 1 * _:= by
        gcongr
        rw [norm_div, Zi (Qj.2 h0)]
        have e: (2: ℂ) - ((2: ℂ) + t * I) = -(t * I):= by ring
        rw [e, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
        have:= Q2 ((2: ℂ) + t * I)
        simpa using this
    _ = _:= one_mul _
theorem vfu :
    ∃ C: ℝ, 0 ≤ C ∧ ∀ x: ℝ, 0 < x → ∀ ρ : ℂ, ρ.re < 1 → ρ ≠ 0 →
      ∫ t, ‖vbC x ρ t‖ ≤ C * x ^ (2: ℝ) / ‖ρ‖ ^ (1 + 1 / 2: ℝ):= by
  obtain ⟨K, hK0, hK⟩ := vcQ (δ := 1) (θ := 1 / 2) ZX
    (by norm_num) (by norm_num)
  refine ⟨3 * K, by positivity, λ x hx ρ hρ k4 ↦ ?_⟩
  obtain ⟨hint, uy⟩ := hK x 2 hx QZ ρ (by norm_num; exact hρ.le)
  simp only [ofReal_ofNat] at hint uy
  have zz: ρ.re < 2:= by linarith
  have ha: 1 < ‖(2: ℂ) - ρ‖ := by
    have:= Xf ((2: ℂ) - ρ); simp at this; linarith
  have hr: 0 < ‖ρ‖ := Qj.2 k4
  calc ∫ t, ‖vbC x ρ t‖
      ≤ ∫ t: ℝ, ‖(x: ℂ) ^ ((2: ℂ) + t * I) / (((2: ℂ) + t * I - ρ) * ((2: ℂ) + t * I + 1))‖
          / ‖(2: ℂ) - ρ‖ :=
        integral_mono (veL hx zz).norm (hint.norm.div_const _)
          (vhI zz)
    _ = (∫ t: ℝ, ‖(x: ℂ) ^ ((2: ℂ) + t * I) / (((2: ℂ) + t * I - ρ) * ((2: ℂ) + t * I + 1))‖)
          / ‖(2: ℂ) - ρ‖ := integral_div _ _
    _ ≤ K * x ^ (2: ℝ) * (1 + ‖ρ‖) ^ (-(1 / 2: ℝ)) / ‖(2: ℂ) - ρ‖ := by gcongr
    _ ≤ 3 * K * x ^ (2: ℝ) / ‖ρ‖ ^ (1 + 1 / 2: ℝ):= by
        have a4: ‖ρ‖ ≤ 3 * ‖(2: ℂ) - ρ‖ := by
          have:= ZB (2: ℂ) ((2: ℂ) - ρ)
          simp at this
          linarith
        have y5: ‖ρ‖ ^ (1 / 2: ℝ) ≤ (1 + ‖ρ‖) ^ (1 / 2: ℝ) :=
          Q7 hr.le (by linarith) (by norm_num)
        rw [Z0 (by positivity), Zf hr, ZG]
        have hp1: 0 < (1 + ‖ρ‖) ^ (1 / 2: ℝ):= by positivity
        have hp2: 0 < ‖ρ‖ ^ (1 / 2: ℝ):= by positivity
        have hxk: 0 ≤ K * x ^ (2: ℝ):= by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc K * x ^ (2: ℝ) * ((1 + ‖ρ‖) ^ (1 / 2: ℝ))⁻¹ * (‖ρ‖ * ‖ρ‖ ^ (1 / 2: ℝ))
            ≤ K * x ^ (2: ℝ) * ((1 + ‖ρ‖) ^ (1 / 2: ℝ))⁻¹
                * (3 * ‖(2: ℂ) - ρ‖ * (1 + ‖ρ‖) ^ (1 / 2: ℝ)):= by
              gcongr
          _ = 3 * K * x ^ (2: ℝ) * ‖(2: ℂ) - ρ‖ := by
              field_simp
end Erdos985.Analytic.IdentityAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory IdentityAux
open scoped Classical
variable {N: ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.BoundsAux
open Complex
lemma viR (x: ℕ) (hx: 1 ≤ x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    vcY x ρ = 2 / (ρ * (2 - ρ)) - (3 / (x: ℂ)) / ((2 - ρ) * (1 + ρ))
      - (x: ℂ) ^ ρ / (ρ * (ρ + 1)):= by
  have h0: ρ ≠ 0:= λ h ↦ by rw [h] at hρ; norm_num at hρ
  have h2: (2: ℂ) - ρ ≠ 0:= λ h ↦ by
    have:= congrArg Complex.re h; simp [hρ] at this; norm_num at this
  have h1: (1: ℂ) + ρ ≠ 0:= λ h ↦ by
    have:= congrArg Complex.re h; simp [hρ] at this; norm_num at this
  have wg : ρ + 1 ≠ 0:= by rwa [add_comm]
  have a2: (x: ℂ) ≠ 0:= by exact_mod_cast (show x ≠ 0 by omega)
  unfold vcY
  rw [cpow_neg_one]
  field_simp
  ring
lemma vic {ρ : ℂ} (hρ : ρ.re = 1 / 2): ‖(2: ℂ) - ρ‖ = ‖ρ + 1‖ := by
  rw [← Complex.norm_conj (ρ + 1)]
  congr 1
  apply Complex.ext <;> norm_num [hρ]
lemma vch {ρ : ℂ} (hρ : ρ.re = 1 / 2): ‖ρ‖ ≤ ‖ρ + 1‖ := by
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
lemma viM (f: ℕ → ℝ) (n: ℕ) :
    LSeries.term (λ n ↦ (f n: ℂ)) 2 n = ((f n / (n: ℝ) ^ 2: ℝ): ℂ):= by
  rcases X4 n 0 with rfl | hn
  · simp
  · rw [ZJ hn, Complex.cpow_ofNat]
    push_cast
    rfl
lemma veV (f: ℕ → ℝ) :
    LSeries (λ n ↦ (f n: ℂ)) 2 = ((∑' n: ℕ, f n / (n: ℝ) ^ 2: ℝ): ℂ):= by
  rw [LSeries, Complex.ofReal_tsum]
  exact Z4 (viM f)
lemma vgz (f: ℕ → ℝ) (h: LSeriesSummable (λ n ↦ (f n: ℂ)) 2) :
    Summable λ n: ℕ ↦ f n / (n: ℝ) ^ 2:= by
  have: LSeries.term (λ n ↦ (f n: ℂ)) 2 =
      λ n ↦ ((f n / (n: ℝ) ^ 2: ℝ): ℂ):= funext (viM f)
  rw [LSeriesSummable, this] at h
  exact Complex.summable_ofReal.mp h
lemma re2: 1 < (2: ℂ).re:= by norm_num
lemma viC: Summable λ n: ℕ ↦ Real.log n / (n: ℝ) ^ 2:= by
  refine vgz (λ n ↦ Real.log n) ?_
  have:= (LSeriesSummable_vonMangoldt re2).convolution (LSeriesSummable_one_iff.mpr re2)
  rw [convolution_vonMangoldt_const_one] at this
  convert this using 2 with n
  simp [Complex.natCast_log]
lemma vjs :
    (∑' n: ℕ, (Λ n: ℝ) / (n: ℝ) ^ 2) * (∑' n: ℕ, (1: ℝ) / (n: ℝ) ^ 2) =
      ∑' n: ℕ, Real.log n / (n: ℝ) ^ 2:= by
  have h:= LSeries_convolution' (LSeriesSummable_vonMangoldt re2)
    (LSeriesSummable_one_iff.mpr re2)
  rw [convolution_vonMangoldt_const_one] at h
  have e1:= veV (λ n ↦ (Λ n: ℝ))
  have e2:= veV (λ _ ↦ (1: ℝ))
  have e3:= veV (λ n: ℕ ↦ Real.log n)
  have h1: (1: ℕ → ℂ) = λ _ ↦ ((1: ℝ): ℂ):= by ext; simp
  have h3: (λ n: ℕ ↦ Complex.log n) = λ n: ℕ ↦ ((Real.log n: ℝ): ℂ):= by
    ext n; simp [Complex.natCast_log]
  rw [h1, h3, e1, e2, e3] at h
  exact_mod_cast h.symm
lemma vjq {c y: ℝ} (hc: 2 ≤ c) (hcy: c ≤ y) :
    Real.log y / y ^ 2 ≤ Real.log c / c ^ 2:= by
  have hc0: 0 < c:= by linarith
  have r3: 0 < y:= by linarith
  have hL: 2 / 3 ≤ Real.log c:= by
    have:= Qk (by norm_num) hc
    linarith [Z8]
  have b2: Real.log y - Real.log c ≤ y / c - 1:= by
    rw [← Zs r3.ne' hc0.ne']
    exact Q9 (by positivity)
  have b90 : (Real.log y - Real.log c) * c ≤ y - c:= by
    have: y / c - 1 = (y - c) / c:= by field_simp
    rw [this, le_div_iff₀ hc0] at b2; exact b2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1: 0 ≤ y - c:= by linarith
  have: (y - c) * c ≤ Real.log c * (y - c) * (y + c):= by
    have: c ≤ Real.log c * (y + c):= by nlinarith
    nlinarith
  nlinarith
noncomputable def G2 (x: ℝ): ℝ := (Real.log x + 1) / x
lemma vgH {t: ℝ} (ht: 0 < t) :
    HasDerivAt G2 (-(Real.log t / t ^ 2)) t:= by
  have h1: HasDerivAt (λ x ↦ Real.log x + 1) (t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').add_const 1
  have:= h1.div (hasDerivAt_id' t) ht.ne'
  unfold G2
  convert this using 1
  all_goals try with_reducible_and_instances rfl
  field_simp
  ring
lemma vjr {x: ℝ} (hx: 2 ≤ x) :
    Real.log (x + 1) / (x + 1) ^ 2 ≤ G2 x - G2 (x + 1):= by
  obtain ⟨c, hc, ut⟩ := exists_hasDerivAt_eq_slope G2 (λ t ↦ -(Real.log t / t ^ 2))
    (by linarith: x < x + 1)
    (λ t ht ↦ (vgH (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (λ t ht ↦ vgH (by linarith [ht.1]))
  have: G2 x - G2 (x + 1) = Real.log c / c ^ 2:= by
    rw [show x + 1 - x = 1 by ring, div_one] at ut
    linarith
  rw [this]
  exact vjq (by linarith [hc.1]) hc.2.le
lemma vjh {x: ℝ} (hx: 1 ≤ x): 0 ≤ G2 x:= by
  unfold G2
  have:= Qs hx
  have: 0 < x:= by linarith
  positivity
lemma vjn (K: ℕ) (hK: 3 ≤ K) :
    ∑' i: ℕ, Real.log ((i + K: ℕ): ℝ) / (((i + K: ℕ): ℝ)) ^ 2 ≤ G2 ((K: ℝ) - 1):= by
  have of : (3: ℝ) ≤ K:= by exact_mod_cast hK
  refine Real.tsum_le_of_sum_range_le (λ i ↦ ?_) (λ M ↦ ?_)
  · have: (1: ℝ) ≤ ((i + K: ℕ): ℝ):= by push_cast; linarith [(i.cast_nonneg: (0: ℝ) ≤ i)]
    have:= Qs this
    positivity
  · have se:= Xh (λ i: ℕ ↦ G2 ((K: ℝ) - 1 + i)) M
    simp only [Nat.cast_zero, add_zero] at se
    have hG: 0 ≤ G2 ((K: ℝ) - 1 + M) :=
      vjh (by linarith [(M.cast_nonneg: (0: ℝ) ≤ M)])
    refine Qc (Qt (λ i _ ↦ ?_)) (le_of_eq_of_le se (by linarith))
    have hx: (2: ℝ) ≤ (K: ℝ) - 1 + i:= by linarith [(i.cast_nonneg: (0: ℝ) ≤ i)]
    have:= vjr hx
    push_cast
    rw [show (K: ℝ) - 1 + ((i: ℝ) + 1) = (K: ℝ) - 1 + i + 1 by ring,
      show (i: ℝ) + K = (K: ℝ) - 1 + i + 1 by ring]
    exact this
lemma vjw: ∑' n: ℕ, Real.log n / (n: ℝ) ^ 2 ≤ 0.962:= by
  obtain ⟨l2, l3, l5, -, -, -, -, -⟩ := ConstantsAux.viH
  have hD:= (viC.sum_add_tsum_nat_add 7).symm
  have ud:= vjn 7 (by norm_num)
  simp only [QB, XQ] at hD
  norm_num at hD ud
  unfold G2 at ud
  have e4: Real.log 4 = 2 * Real.log 2:= by
    rw [show (4: ℝ) = 2^2 by norm_num]; simp [Qu, Qn]
  have e6: Real.log 6 = Real.log 2 + Real.log 3:= by
    rw [show (6: ℝ) = 2 * 3 by norm_num]; simp [Qu, Qn]
  rw [hD]
  norm_num [e4, e6] at ud ⊢
  linarith
lemma vjv: ∑' n: ℕ, (Λ n: ℝ) / (n: ℝ) ^ 2 ≤ 0.6:= by
  have a1:= vjs
  have hZ: ∑' n: ℕ, (1: ℝ) / (n: ℝ) ^ 2 = π ^ 2 / 6:= hasSum_zeta_two.tsum_eq
  have hD:= vjw
  have hS: 0 ≤ ∑' n: ℕ, (Λ n: ℝ) / (n: ℝ) ^ 2 :=
    Zb λ n ↦ QD vonMangoldt_nonneg (by positivity)
  rw [hZ] at a1
  have r6: (1.643: ℝ) ≤ π ^ 2 / 6:= by
    nlinarith [Real.pi_gt_d2, mul_self_le_mul_self (by norm_num: (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le]
  set S:= ∑' n: ℕ, (Λ n: ℝ) / (n: ℝ) ^ 2
  by_contra h
  have h' := (not_le.mp h).le
  nlinarith [Qw h' r6 (by norm_num) hS]
end Erdos985.Analytic.BoundsAux
namespace Erdos985.Analytic
open Complex BoundsAux
variable {N: ℕ} [NeZero N]
end Erdos985.Analytic
end
section
open Complex Filter Topology Set
namespace Erdos985.Analytic.BoundsAux
noncomputable def rD (x: ℝ): ℝ := deriv (Real.log ∘ Real.Gamma) x
lemma veS {x: ℝ} (hx: 0 < x): digamma (x: ℂ) = (rD x: ℂ):= by
  have d5: ∀ m: ℕ, (x: ℂ) ≠ -m:= λ m h ↦ by
    have:= congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have sw: ∀ m: ℕ, x ≠ -m:= λ m h ↦ by linarith [m.cast_nonneg (α := ℝ)]
  have h1:= ((Complex.differentiableAt_Gamma _ d5).hasDerivAt).comp_ofReal
  have h2:= ((Real.differentiableAt_Gamma sw).hasDerivAt).ofReal_comp
  have i8: (λ t: ℝ ↦ Complex.Gamma (t: ℂ)) = λ t ↦ ((Real.Gamma t: ℝ): ℂ) :=
    funext Complex.Gamma_ofReal
  rw [i8] at h1
  have hd:= h1.unique h2
  rw [digamma_def, logDeriv_apply, hd, Complex.Gamma_ofReal, rD, Function.comp_def,
    deriv.log (Real.differentiableAt_Gamma sw) (Real.Gamma_pos_of_pos hx).ne']
  push_cast
  rfl
lemma veX {x: ℝ} (hx: 1 < x): Real.log (x - 1) ≤ rD x ∧ rD x ≤ Real.log x:= by
  let f:= Real.log ∘ Real.Gamma
  have hc: ConvexOn ℝ (Ioi 0) f:= Real.convexOn_log_Gamma
  have oe (y: ℝ) (hy: 0 < y): f (y + 1) = f y + Real.log y:= by
    simp only [f, Function.comp_apply, Real.Gamma_add_one hy.ne',
      Qu hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have fp {y: ℝ} (hy: 0 < y): DifferentiableAt ℝ f y:= by
    refine ((Real.differentiableAt_Gamma ?_).log (Real.Gamma_ne_zero ?_)) <;>
    exact λ m ↦ QI (by linarith [m.cast_nonneg (α := ℝ)])
  constructor
  · refine (QA ?_).trans (hc.slope_le_deriv (mem_Ioi.mpr (by linarith: (0:ℝ) < x - 1))
      (mem_Ioi.mpr (by linarith: (0:ℝ) < x)) (by linarith) (fp (by linarith)))
    rw [slope_def_field, show x - (x - 1) = (1:ℝ) by ring, div_one]
    have:= oe (x - 1) (by linarith)
    rw [show x - 1 + 1 = x by ring] at this
    linarith
  · refine (hc.deriv_le_slope (mem_Ioi.mpr (by linarith: (0:ℝ) < x))
      (mem_Ioi.mpr (by linarith: (0:ℝ) < x + 1)) (by linarith) (fp (by linarith))).trans
      (QA ?_)
    rw [slope_def_field, show x + 1 - x = (1:ℝ) by ring, div_one, oe x (by linarith)]
    ring
lemma vgk {a b: ℝ} (ha: 0 < a) (hb: 0 < b): Real.log a - Real.log b ≤ a / b - 1:= by
  rw [← Zs ha.ne' hb.ne']
  exact Q9 (by positivity)
lemma vil {x: ℝ} (hx: 0 < x) :
    Tendsto (λ n: ℕ ↦ rD (x + n) - rD (1 + n)) atTop (𝓝 0):= by
  have hC:= tendsto_const_div_atTop_nhds_zero_nat (x + 4)
  have w2 := hC.neg
  rw [neg_zero] at w2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' w2 hC ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have r8 : (2: ℝ) ≤ n:= by exact_mod_cast hn
    obtain ⟨l1, -⟩ := veX (x:= x + n) (by linarith)
    obtain ⟨-, u2⟩ := veX (x:= 1 + n) (by linarith)
    have:= vgk (a:= 1 + n) (b:= x + n - 1) (by linarith) (by linarith)
    have hq: (1 + n) / (x + n - 1) - 1 ≤ (x + 4) / n:= by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have r8 : (2: ℝ) ≤ n:= by exact_mod_cast hn
    obtain ⟨-, u1⟩ := veX (x:= x + n) (by linarith)
    obtain ⟨l2, -⟩ := veX (x:= 1 + n) (by linarith)
    rw [show 1 + (n: ℝ) - 1 = n by ring] at l2
    have:= vgk (a:= x + n) (b:= n) (by linarith) (by linarith)
    have hq: (x + n) / n - 1 ≤ (x + 4) / n:= by
      rw [div_sub_one (by linarith)]
      exact Qp (by linarith) (by linarith)
    linarith
lemma norm_term_le {w: ℂ} (hw: 1 / 2 < w.re) (k: ℕ) :
    ‖1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + w)‖ ≤ 2 * (‖w‖ + 1) / ((k: ℝ) + 1) ^ 2:= by
  have tm: ((k: ℂ) + 1) ≠ 0:= by exact_mod_cast (Nat.succ_ne_zero k)
  have f4: ((k: ℝ) + 1) / 2 ≤ ‖(k: ℂ) + w‖ := by
    refine Qc ?_ (Xf _)
    simp
    linarith [k.cast_nonneg (α := ℝ)]
  have hkw: ((k: ℂ) + w) ≠ 0:= by
    intro h; rw [h, norm_zero] at f4; linarith [k.cast_nonneg (α := ℝ)]
  rw [div_sub_div _ _ tm hkw, norm_div, norm_mul]
  have e1: ‖(k: ℂ) + 1‖ = (k: ℝ) + 1:= by exact_mod_cast Complex.norm_natCast (k + 1)
  rw [e1]
  have eu: ‖1 * ((k: ℂ) + w) - (k + 1) * 1‖ ≤ ‖w‖ + 1:= by
    rw [show 1 * ((k: ℂ) + w) - (k + 1) * 1 = w - 1 by ring]
    exact (ZB _ _).trans (by simp)
  have di: (0: ℝ) < k + 1:= by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have: 0 ≤ ‖w‖ + 1:= by positivity
  calc ‖1 * ((k: ℂ) + w) - (k + 1) * 1‖ * ((k: ℝ) + 1) ^ 2
      ≤ (‖w‖ + 1) * ((k: ℝ) + 1) ^ 2:= by gcongr
    _ ≤ 2 * (‖w‖ + 1) * (((k: ℝ) + 1) * ‖(k: ℂ) + w‖):= by
      nlinarith [Qa f4 (by positivity: 0 ≤ 2 * (‖w‖ + 1) * ((k: ℝ) + 1))]
lemma vey: Summable λ k: ℕ ↦ 1 / ((k: ℝ) + 1) ^ 2:= by
  have:= (Zg 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this
lemma vgJ {w: ℂ} (hw: 1 / 2 < w.re) :
    Summable λ k: ℕ ↦ 1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + w):= by
  refine ZF ?_ (norm_term_le hw)
  exact (vey.mul_left (2 * (‖w‖ + 1))).congr (λ k ↦ by ring)
lemma vgQ {x: ℝ} (hx: 1 / 2 < x) :
    HasSum (λ k: ℕ ↦ 1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + x)) (digamma x - digamma 1):= by
  have a2: 0 < x:= by linarith
  have dc : ∀ m: ℕ, (x: ℂ) ≠ -m:= λ m h ↦ by
    have:= congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have wg : ∀ m: ℕ, (1: ℂ) ≠ -m:= λ m h ↦ by
    have:= congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have ep: ∀ n: ℕ, ∑ k ∈ Finset.range n, (1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + x)) =
      (digamma x - digamma 1) - (digamma ((x + n: ℝ): ℂ) - digamma ((1 + n: ℝ): ℂ)):= by
    intro n
    push_cast
    rw [digamma_apply_add_nat dc n, digamma_apply_add_nat wg n, Zz]
    simp only [one_div, add_comm (1: ℂ), add_comm (x: ℂ)]
    ring
  have hs:= vgJ (w:= (x: ℂ)) (by simpa using hx)
  rw [hs.hasSum_iff_tendsto_nat]
  simp_rw [ep]
  rw [show nhds (digamma (x: ℂ) - digamma 1) = nhds (digamma (x: ℂ) - digamma 1 - 0) by simp]
  refine QP.sub ?_
  have: (λ n: ℕ ↦ digamma ((x + n: ℝ): ℂ) - digamma ((1 + n: ℝ): ℂ)) =
      λ n: ℕ ↦ ((rD (x + n) - rD (1 + n): ℝ): ℂ):= by
    funext n
    rw [veS (by positivity), veS (by positivity)]
    push_cast; ring
  rw [this, show (0: ℂ) = ((0: ℝ): ℂ) by simp]
  exact (Complex.continuous_ofReal.tendsto _).comp (vil a2)
lemma vfC :
    DifferentiableOn ℂ digamma {z: ℂ | 0 < z.re} := by
  have ho: IsOpen {z: ℂ | 0 < z.re} := isOpen_lt Qd ZI
  have d5: ∀ z ∈ {z: ℂ | 0 < z.re}, ∀ m: ℕ, z ≠ -m:= λ z hz m h ↦ by
    rw [h] at hz; simp at hz; linarith [m.cast_nonneg (α := ℝ)]
  have hG: DifferentiableOn ℂ Gamma {z: ℂ | 0 < z.re} := λ z hz ↦
    (Complex.differentiableAt_Gamma z (d5 z hz)).differentiableWithinAt
  have: digamma = λ z ↦ deriv Gamma z / Gamma z:= by
    funext z; rw [digamma_def, logDeriv_apply]
  rw [this]
  exact (hG.deriv ho).div hG (λ z hz ↦ Complex.Gamma_ne_zero_of_re_pos hz)
lemma vfg (R: ℝ) :
    DifferentiableOn ℂ (λ z ↦ ∑' k: ℕ, (1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + z)))
      ({z: ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 R):= by
  refine differentiableOn_tsum_of_summable_norm (u:= λ k: ℕ ↦ 2 * (R + 1) / ((k: ℝ) + 1) ^ 2)
    (F:= λ (k: ℕ) (z: ℂ) ↦ 1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + z))
    ?_ (λ k ↦ ?_) ((isOpen_lt Qd ZI).inter Metric.isOpen_ball)
    (λ k z hz ↦ ?_)
  · exact (vey.mul_left (2 * (R + 1))).congr (λ k ↦ by ring)
  · intro z hz
    have tj: (k: ℂ) + z ≠ 0:= by
      intro h
      have h1:= congrArg Complex.re h
      have h2: 1 / 2 < z.re:= hz.1
      simp only [add_re, natCast_re, zero_re] at h1
      linarith [k.cast_nonneg (α := ℝ)]
    have: DifferentiableAt ℂ (λ z: ℂ ↦ 1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + z)) z:= by
      fun_prop (disch:= exact tj)
    exact this.differentiableWithinAt
  · refine (norm_term_le hz.1 k).trans ?_
    have hz2: ‖z‖ < R:= by simpa using hz.2
    gcongr
lemma vhm :
    ∃ᶠ z in 𝓝[≠] (1: ℂ), (digamma z - digamma 1) =
      ∑' k: ℕ, (1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + z)):= by
  let u: ℕ → ℂ := λ n ↦ ((1 + 1 / ((n: ℝ) + 1): ℝ): ℂ)
  have hu: Tendsto u atTop (𝓝[≠] (1: ℂ)):= by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Qe (λ n ↦ ?_)⟩
    · have:= (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1: ℝ))
      rw [add_zero] at this
      have:= (Complex.continuous_ofReal.tendsto _).comp this
      simpa [u, Function.comp_def] using this
    · simp only [mem_compl_iff, mem_singleton_iff, u]
      intro h
      have h1:= congrArg Complex.re h
      simp only [ofReal_re, one_re] at h1
      have: (0: ℝ) < 1 / ((n: ℝ) + 1):= by positivity
      linarith
  refine hu.frequently (Frequently.of_forall (λ n ↦ ?_))
  have hx: 1 / 2 < (1 + 1 / ((n: ℝ) + 1)):= by
    have: 0 < 1 / ((n: ℝ) + 1):= by positivity
    linarith
  exact (vgQ hx).tsum_eq.symm
theorem vgs {w: ℂ} (hw: 1 / 2 < w.re) :
    HasSum (λ k: ℕ ↦ 1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + w)) (digamma w - digamma 1):= by
  have hUo: IsOpen ({z: ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    (isOpen_lt Qd ZI).inter Metric.isOpen_ball
  have hUc: IsPreconnected ({z: ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).isPreconnected
  have hF: DifferentiableOn ℂ (λ z ↦ digamma z - digamma 1)
      ({z: ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)):= by
    refine (vfC.mono (λ z hz ↦ ?_)).sub_const _
    have h: 1 / 2 < z.re:= hz.1
    show 0 < z.re
    linarith
  have h1U: (1: ℂ) ∈ ({z: ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ⟨by norm_num, by rw [QT, dist_zero_right, norm_one]; linarith [norm_nonneg w]⟩
  have i8:= (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    ((vfg _).analyticOnNhd hUo) hUc h1U vhm
  have hwU: w ∈ ({z: ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)):= ⟨hw, by simp⟩
  have:= i8 hwU
  simp only at this
  rw [this]
  exact (vgJ hw).hasSum
end Erdos985.Analytic.BoundsAux
end
section
open Filter Topology
namespace Erdos985.Analytic.BoundsAux
noncomputable def tau (x: ℝ) (m: ℕ): ℝ :=
  if m = 0 then (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x)
  else if m = 1 then (1 - 1 / x) / 3 - (1 - 1 / x - 1 / x * Real.log x)
  else (1 - 1 / x) / (2 + m) - ((1 / x) ^ m / (m * (m - 1)) + 1 / m - (1 / x) / (m - 1))
lemma vjo (y p M K: ℝ) (i6: 0 ≤ p) (hp: p ≤ y) (hK: 0 ≤ K) (hM: 2 * (K + 1) ≤ M) :
    -(1 / 2) * (1 / ((K + 1) * (K + 2))) ≤
      (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1)):= by
  have h1: M - 1 ≠ 0:= by intro h; linarith
  have h2: M ≠ 0:= by intro h; linarith
  have h3: 2 + M ≠ 0:= by intro h; linarith
  have h4: K + 1 ≠ 0:= by intro h; linarith
  have h5: K + 2 ≠ 0:= by intro h; linarith
  have e: (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1))
      - -(1 / 2) * (1 / ((K + 1) * (K + 2))) =
      ((M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K) + (K + 1) * (K + 2) * (4 * M - 4) * y
        + 2 * (K + 1) * (K + 2) * (M + 2) * (y - p)) / (2 * M * (K + 1) * (K + 2) * (M - 1) * (2 + M)):= by
    field_simp
    ring
  rw [← QX, e]
  have hy: 0 ≤ y:= i6.trans hp
  apply QD
  · have: 0 ≤ M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K:= by nlinarith
    have: 0 ≤ (M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K):= Qm (by linarith) this
    have: 0 ≤ (K + 1) * (K + 2) * (4 * M - 4) * y :=
      Qm (Qm (by positivity) (by linarith)) hy
    have: 0 ≤ 2 * (K + 1) * (K + 2) * (M + 2) * (y - p) :=
      Qm (Qm (by positivity) (by linarith)) (by linarith)
    linarith
  · have: 0 ≤ M - 1:= by linarith
    have: 0 ≤ M:= by linarith
    positivity
lemma vji (y p K: ℝ) (i6: 0 ≤ p) (hy: 0 ≤ y) (hK: 0 ≤ K) :
    (1 - y) / (2 + 2 * (K + 1)) - (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1))
      - y / (2 * (K + 1) - 1)) ≤ (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))):= by
  have h1: 2 * K + 1 ≠ 0:= by intro h; linarith
  have wg : 2 * (K + 1) - 1 ≠ 0:= by intro h; linarith
  have h4: K + 1 ≠ 0:= by intro h; linarith
  have h5: K + 2 ≠ 0:= by intro h; linarith
  have e: (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))) - ((1 - y) / (2 + 2 * (K + 1)) -
      (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1)) - y / (2 * (K + 1) - 1))) =
      (K * p + 3 * K * y + 2 * p) / (2 * (K + 1) * (K + 2) * (2 * K + 1)):= by
    field_simp
    ring
  rw [← QX, e]
  positivity
lemma vjj (y p K: ℝ) (i6: 0 ≤ p) (hy: 0 ≤ y) (hK: 0 ≤ K) :
    (1 - y) / (2 + (2 * (K + 1) + 1)) - (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1))
      + 1 / (2 * (K + 1) + 1) - y / (2 * (K + 1) + 1 - 1))
      ≤ 3 * y / 4 * (1 / ((K + 1) * (K + 2))):= by
  have h1: 2 * K + 3 ≠ 0:= by intro h; linarith
  have h2: 2 * K + 5 ≠ 0:= by intro h; linarith
  have h4: K + 1 ≠ 0:= by intro h; linarith
  have h5: K + 2 ≠ 0:= by intro h; linarith
  have e: 3 * y / 4 * (1 / ((K + 1) * (K + 2))) - ((1 - y) / (2 + (2 * (K + 1) + 1)) -
      (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1)) + 1 / (2 * (K + 1) + 1)
        - y / (2 * (K + 1) + 1 - 1))) =
      (4 * K ^ 2 * p + 8 * K ^ 2 + 18 * K * p + 6 * K * y + 24 * K + 20 * p + 9 * y + 16) /
        (4 * (K + 1) * (K + 2) * (2 * K + 3) * (2 * K + 5)):= by
    field_simp
    ring
  rw [← QX, e]
  positivity
lemma vjg (x: ℝ) (hx: 1 ≤ x) (k: ℕ) (m: ℕ) (hm: 2 * (k + 1) ≤ m) :
    -(1 / 2) * (1 / (((k: ℝ) + 1) * ((k: ℝ) + 2))) ≤ tau x m:= by
  have g1: m ≠ 0:= by omega
  have bj: m ≠ 1:= by omega
  simp only [tau, g1, bj, ite_false]
  have r3: 0 < 1 / x:= by positivity
  have nq: 1 / x ≤ 1:= by rw [Zi (by linarith)]; exact hx
  exact vjo _ _ _ _ (by positivity) (pow_le_of_le_one r3.le nq g1) (Qi k)
    (by exact_mod_cast hm)
lemma vhB (x: ℝ) (hx: 1 ≤ x) (k: ℕ) :
    tau x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2 * (1 / (((k: ℝ) + 1) * ((k: ℝ) + 2))):= by
  have g1: 2 * (k + 1) ≠ 0:= by omega
  have bj: 2 * (k + 1) ≠ 1:= by omega
  simp only [tau, g1, bj, ite_false]
  have r3: 0 < 1 / x:= by positivity
  have:= vji (1 / x) ((1 / x) ^ (2 * (k + 1))) k (by positivity) r3.le (Qi k)
  push_cast
  exact this
lemma vja (x: ℝ) (hx: 1 ≤ x) (k: ℕ) :
    tau x (2 * (k + 1) + 1) ≤ 3 * (1 / x) / 4 * (1 / (((k: ℝ) + 1) * ((k: ℝ) + 2))):= by
  have g1: 2 * (k + 1) + 1 ≠ 0:= by omega
  have bj: 2 * (k + 1) + 1 ≠ 1:= by omega
  simp only [tau, g1, bj, ite_false]
  have r3: 0 < 1 / x:= by positivity
  have:= vjj (1 / x) ((1 / x) ^ (2 * (k + 1) + 1)) k (by positivity) r3.le
    (Qi k)
  push_cast
  exact this
lemma vdh: HasSum (λ k: ℕ ↦ 1 / (((k: ℝ) + 1) * ((k: ℝ) + 2))) 1:= by
  rw [hasSum_iff_tendsto_nat_of_nonneg (λ k ↦ by positivity)]
  have sn: ∀ n: ℕ, ∑ i ∈ Finset.range n, 1 / (((i: ℝ) + 1) * ((i: ℝ) + 2)) =
      1 - 1 / ((n: ℝ) + 1):= by
    intro n
    have:= Xh (λ i: ℕ ↦ 1 / ((i: ℝ) + 1)) n
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at this
    rw [← this]
    refine Zx rfl (λ i _ ↦ ?_)
    field_simp
    ring
  simp_rw [sn]
  have:= tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1: ℝ)
  simpa using this
theorem vih (x: ℝ) (hx: 1 ≤ x) (a: ℕ) (ha: a ≤ 1) :
    Summable (λ k: ℕ ↦ tau x (2 * k + a)) ∧
      |∑' k: ℕ, tau x (2 * k + a)| ≤ Real.log x + 1:= by
  set y:= 1 / x with hy
  have r3: 0 < y:= by positivity
  have nq: y ≤ 1:= by rw [hy, Zi (by linarith)]; exact hx
  have hL: 0 ≤ Real.log x:= Qs hx
  have hL1: 1 - y ≤ Real.log x:= by
    have:= ZA (by linarith: 0 < x)
    rwa [hy, one_div]
  set u: ℕ → ℝ := λ k ↦ 1 / (((k: ℝ) + 1) * ((k: ℝ) + 2)) with hu
  have i2: ∀ k, 0 ≤ u k:= λ k ↦ by positivity
  set B: ℝ := if a = 0 then (3 * y - 1) / 2 else 3 * y / 4 with hB
  have ns: ∀ k: ℕ, tau x (2 * (k + 1) + a) ≤ B * u k:= by
    intro k
    rcases Xl.mp ha with rfl | rfl
    · simp only [hB, ↓reduceIte]; exact vhB x hx k
    · simp only [hB, one_ne_zero, ite_false]; exact vja x hx k
  have i3: ∀ k: ℕ, -(1 / 2) * u k ≤ tau x (2 * (k + 1) + a) :=
    λ k ↦ vjg x hx k _ (by omega)
  have hB1: |B| ≤ 1:= by
    rw [hB]; split_ifs <;> rw [Xe] <;> constructor <;> linarith
  have hg: Summable (λ k: ℕ ↦ tau x (2 * (k + 1) + a)):= by
    refine ZF vdh.summable (λ k ↦ ?_)
    rw [Real.norm_eq_abs, Xe]
    have h1:= ns k
    have h2:= i3 k
    have h3: B * u k ≤ u k:= by
      have:= (Xe.mp hB1).2
      nlinarith [i2 k]
    constructor <;> nlinarith [i2 k]
  have hS: Summable (λ k: ℕ ↦ tau x (2 * k + a)):= by
    exact (Zg 1).mp hg
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have e1: (λ k: ℕ ↦ tau x (2 * (k + 1) + a)) = λ k: ℕ ↦ tau x (2 * (k + 1) + a):= rfl
  have a4: ∑' k: ℕ, tau x (2 * (k + 1) + a) ≤ B:= by
    have:= Zv ns hg (vdh.summable.mul_left B)
    rwa [QK, vdh.tsum_eq, mul_one] at this
  have bo: -(1 / 2) ≤ ∑' k: ℕ, tau x (2 * (k + 1) + a):= by
    have:= Zv i3 (vdh.summable.mul_left _) hg
    rwa [QK, vdh.tsum_eq, mul_one] at this
  rcases Xl.mp ha with rfl | rfl
  · simp only [hB, ite_true] at a4
    simp only [mul_zero, add_zero, tau, ite_true] at a4 bo ⊢
    rw [← hy] at *
    rw [Xe]; constructor <;> linarith
  · simp only [hB, one_ne_zero, ite_false] at a4
    simp only [mul_zero, zero_add, tau, ite_true, one_ne_zero, ite_false] at a4 bo ⊢
    rw [← hy] at *
    have hyL: y * Real.log x ≤ Real.log x:= by nlinarith
    rw [Xe]; constructor <;> nlinarith [Qm r3.le hL]
end Erdos985.Analytic.BoundsAux
end
section
open Complex MeasureTheory Filter Topology
namespace Erdos985.Analytic.BoundsAux
lemma vgE {N: ℕ} (χ : DirichletCharacter ℂ N) {s: ℂ} (hs: 1 < s.re) :
    HasSum (λ k: ℕ ↦ 1 / (2 + ((2 * k + vbK χ : ℕ): ℂ))
        - 1 / (s + ((2 * k + vbK χ : ℕ): ℂ)))
      (vaR χ s - vaR χ 2):= by
  have f5: (0: ℝ) ≤ (vbK χ : ℝ):= Qi _
  have hw: 1 / 2 < ((s + (vbK χ : ℂ)) / 2).re:= by
    simp only [div_re, add_re, natCast_re, re_ofNat]
    norm_num
    linarith
  have rs: 1 / 2 < ((2 + (vbK χ : ℂ)) / 2).re:= by
    simp only [div_re, add_re, natCast_re, re_ofNat]
    norm_num
    linarith
  have h:= ((vgs hw).sub (vgs rs)).mul_left (1 / 2)
  unfold vaR
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  · funext k
    have hh (u z: ℂ): 1 / 2 * (1 / (u + z / 2)) = 1 / (2 * u + z):= by
      rw [XY]; congr 1; ring
    rw [show (1 / 2: ℂ) * (1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + (s + (vbK χ : ℂ)) / 2)
        - (1 / ((k: ℂ) + 1) - 1 / ((k: ℂ) + (2 + (vbK χ : ℂ)) / 2)))
        = 1 / 2 * (1 / ((k: ℂ) + (2 + (vbK χ : ℂ)) / 2))
          - 1 / 2 * (1 / ((k: ℂ) + (s + (vbK χ : ℂ)) / 2)) by ring, hh, hh]
    push_cast
    congr 1 <;> congr 1 <;> ring
  · ring
noncomputable def vdx (x: ℕ) (m: ℕ) (t: ℝ): ℂ :=
  (1 / (2 + (m: ℂ)) - 1 / (((2: ℂ) + t * I) + (m: ℂ))) * (x: ℂ) ^ ((2: ℂ) + t * I)
    / (((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1))
lemma viN (x m: ℕ) (t: ℝ): vdx x m t =
    1 / (2 + (m: ℂ)) * ((x: ℂ) ^ ((2: ℂ) + t * I) /
      (((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1)))
    - (x: ℂ) ^ ((2: ℂ) + t * I) /
      (((2: ℂ) + t * I - -(m: ℂ)) * ((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1)):= by
  have hm: (0: ℝ) ≤ m:= m.cast_nonneg
  have h0: (2: ℂ) + t * I ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this
  have h1: (2: ℂ) + t * I + 1 ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  have h2: (2: ℂ) + t * I + m ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  have h3: (2: ℂ) + m ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  unfold vdx
  rw [X1]
  field_simp
lemma hw_m (m: ℕ): (-(m: ℂ)).re < 2:= by
  simp only [neg_re, natCast_re]; linarith [(m.cast_nonneg: (0: ℝ) ≤ m)]
lemma vfK (x: ℕ) (hx: 1 ≤ x) (m: ℕ): Integrable (vdx x m):= by
  have a2: (0: ℝ) < x:= by exact_mod_cast hx
  have hK:= PerronAux.vdK (x:= (x: ℝ)) (c:= 2) a2 QZ
  have hP:= PerronAux.vcm (x:= (x: ℝ)) (c:= 2) a2 QZ (hw_m m)
  simp only [ofReal_natCast, ofReal_ofNat] at hK hP
  rw [show vdx x m = _ from funext (viN x m)]
  exact (hK.const_mul _).sub hP
lemma vik (x: ℕ) (hx: 1 ≤ x) (m: ℕ) :
    (1 / (2 * Real.pi): ℂ) * ∫ t: ℝ, vdx x m t = (tau x m: ℂ):= by
  have a2: (0: ℝ) < x:= by exact_mod_cast hx
  have g0: (1: ℝ) ≤ x:= by exact_mod_cast hx
  have hxC: (x: ℂ) ≠ 0:= by exact_mod_cast (show x ≠ 0 by omega)
  have hK:= PerronAux.vdK (x:= (x: ℝ)) (c:= 2) a2 QZ
  have hP:= PerronAux.vcm (x:= (x: ℝ)) (c:= 2) a2 QZ (hw_m m)
  have hC:= viI (x: ℝ) 2 a2 QZ
  simp only [ofReal_natCast, ofReal_ofNat] at hK hP hC
  rw [show vdx x m = _ from funext (viN x m), Wi (hK.const_mul _) hP,
    integral_const_mul, mul_sub, mul_left_comm, hC,
    ZL           (show (0: ℝ) ≤ 1 - 1 / (x: ℝ) by
      rw [QX, Zi a2]; exact g0)]
  rcases m with _ | _ | m
  · have hR:= veJ (x: ℝ) 2 g0 QZ (-((0: ℕ): ℂ)) (by simp)
    simp only [ofReal_natCast, ofReal_ofNat] at hR
    rw [hR]
    simp only [tau, ↓reduceIte]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hR:= vga (x: ℝ) 2 g0 QZ (-((0 + 1: ℕ): ℂ)) (by simp)
    simp only [ofReal_natCast, ofReal_ofNat] at hR
    rw [hR]
    simp only [tau, ↓reduceIte, zero_add, one_ne_zero]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hM: (2: ℝ) ≤ ((m + 1 + 1: ℕ): ℝ):= by push_cast; linarith [(m.cast_nonneg: (0: ℝ) ≤ m)]
    have k6: -((m + 1 + 1: ℕ): ℂ) ≠ 0:= by
      intro h; have:= congrArg Complex.re h; simp at this; linarith
    have i4: -((m + 1 + 1: ℕ): ℂ) ≠ -1:= by
      intro h; have:= congrArg Complex.re h; simp at this; linarith
    have hR:= veO (x: ℝ) 2 g0 QZ _ (hw_m (m + 1 + 1)) k6 i4
    simp only [ofReal_natCast, ofReal_ofNat] at hR
    rw [hR]
    have h0: m + 1 + 1 ≠ 0:= by omega
    have h1: m + 1 + 1 ≠ 1:= by omega
    simp only [tau, h0, h1, ↓reduceIte]
    rw [cpow_neg, cpow_natCast, cpow_neg_one]
    push_cast
    have e1: (m: ℂ) + 1 + 1 ≠ 0:= by
      intro h; have:= congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg: (0: ℝ) ≤ m)]
    have e2: (m: ℂ) + 1 + 1 - 1 ≠ 0:= by
      intro h; have:= congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg: (0: ℝ) ≤ m)]
    have e3: (2: ℂ) + ((m: ℂ) + 1 + 1) ≠ 0:= by
      intro h; have:= congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg: (0: ℝ) ≤ m)]
    have e4: -((m: ℂ) + 1 + 1) + 1 ≠ 0:= by
      intro h; have:= congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg: (0: ℝ) ≤ m)]
    have e5: 1 + -((m: ℂ) + 1 + 1) ≠ 0:= by
      intro h; have:= congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg: (0: ℝ) ≤ m)]
    have e6: (x: ℂ) ^ (m + 1 + 1) ≠ 0:= Zh _ hxC
    simp only [one_div, inv_pow]
    field_simp
    ring
lemma viG (x m: ℕ) (t: ℝ) :
    ‖vdx x m t‖ ≤ 1 / (2 + m) * ‖(x: ℂ) ^ ((2: ℂ) + t * I) /
      (((2: ℂ) + t * I - -(m: ℂ)) * ((2: ℂ) + t * I + 1))‖ := by
  have hm: (0: ℝ) ≤ m:= m.cast_nonneg
  have h0: (2: ℂ) + t * I ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this
  have h1: (2: ℂ) + t * I + 1 ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  have h2: (2: ℂ) + t * I + m ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  have h3: (2: ℂ) + m ≠ 0:= by
    intro h; have:= congrArg Complex.re h; simp at this; linarith
  have e: vdx x m t = (((2: ℂ) + t * I - 2) / ((2: ℂ) + t * I)) * (1 / (2 + (m: ℂ))) *
      ((x: ℂ) ^ ((2: ℂ) + t * I) / (((2: ℂ) + t * I - -(m: ℂ)) * ((2: ℂ) + t * I + 1))):= by
    unfold vdx
    rw [X1]
    field_simp
    ring
  rw [e, norm_mul, norm_mul]
  have hq: ‖((2: ℂ) + t * I - 2) / ((2: ℂ) + t * I)‖ ≤ 1:= by
    rw [norm_div, Zi (Qj.mpr h0)]
    have: (2: ℂ) + t * I - 2 = t * I:= by ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have:= Q2 ((2: ℂ) + t * I)
    simpa using this
  have hn: ‖1 / (2 + (m: ℂ))‖ = 1 / (2 + m):= by
    rw [norm_div, norm_one]
    congr 1
    exact_mod_cast Complex.norm_natCast (2 + m)
  rw [hn]
  have:= norm_nonneg ((x: ℂ) ^ ((2: ℂ) + t * I) /
      (((2: ℂ) + t * I - -(m: ℂ)) * ((2: ℂ) + t * I + 1)))
  have: 0 ≤ 1 / (2 + (m: ℝ)):= by positivity
  calc _ ≤ 1 * (1 / (2 + (m: ℝ))) * ‖(x: ℂ) ^ ((2: ℂ) + t * I) /
      (((2: ℂ) + t * I - -(m: ℂ)) * ((2: ℂ) + t * I + 1))‖ := by gcongr
    _ = _:= by ring
lemma viX (k m: ℕ) (hkm: k ≤ m) :
    (1 + (m: ℝ)) ^ (-(1 / 2: ℝ)) / (2 + m) ≤ ((k: ℝ) + 1) ^ (-(3 / 2: ℝ)):= by
  have hk: (0: ℝ) < (k: ℝ) + 1:= by positivity
  have b96 : (k: ℝ) ≤ m:= by exact_mod_cast hkm
  have e: ((k: ℝ) + 1) ^ (-(3 / 2: ℝ)) = ((k: ℝ) + 1) ^ (-(1 / 2: ℝ)) / ((k: ℝ) + 1):= by
    rw [show (-(3 / 2: ℝ)) = -(1 / 2) + (-1) by norm_num, Zf hk, Real.rpow_neg_one]
    ring
  rw [e]
  apply div_le_div₀ (by positivity) _ hk (by linarith)
  exact QJ hk (by linarith) (by norm_num)
lemma vhV: Summable λ k: ℕ ↦ ((k: ℝ) + 1) ^ (-(3 / 2: ℝ)):= by
  have:= (Zg 1).mpr (Real.summable_nat_rpow.mpr (by norm_num: -(3 / 2: ℝ) < -1))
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
variable {N: ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.ZeroSumAux
open Complex ArithmeticFunction
open scoped Classical
variable {N: ℕ} [NeZero N]
end Erdos985.Analytic.ZeroSumAux
end
section
namespace Erdos985.Analytic.ZeroSumAux
open Complex
variable {N: ℕ} [NeZero N]
end Erdos985.Analytic.ZeroSumAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N: ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N: ℕ} [NeZero N]
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.PrincipalAux
open Complex
theorem vbv {s: ℂ} (hs: 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0:= by
  have r5: s ≠ 0:= λ h ↦ by rw [h] at hs; simp at hs; linarith
  intro h
  apply riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero r5, h, zero_div]
theorem vfo: van 1 = 1:= by simp [van]
theorem vbJ {ρ : ℂ} (hρ : van ρ = 0): 0 < ρ.re ∧ ρ.re < 1:= by
  have k4: ρ ≠ 0:= λ h ↦ by rw [h, vcj] at hρ; exact one_ne_zero hρ
  have da: ρ ≠ 1:= λ h ↦ by rw [h, vfo] at hρ; exact one_ne_zero hρ
  have hΛ : completedRiemannZeta ρ = 0:= by
    rw [vgV k4 da] at hρ
    rcases XT.mp hρ with h | h
    · rcases XT.mp h with h | h
      · exact absurd h k4
      · exact absurd (XR.mp h) da
    · exact h
  constructor
  · by_contra h
    push Not at h
    apply vbv (s:= 1 - ρ) (by simp; linarith)
    rw [completedRiemannZeta_one_sub, hΛ]
  · by_contra h
    push Not at h
    exact vbv h hΛ
theorem veB {ρ : ℂ} (hρ : van ρ = 0): analyticOrderNatAt van ρ ≠ 0:= by
  have n0: AnalyticOnNhd ℂ van Set.univ :=
    vbs.differentiableOn.analyticOnNhd isOpen_univ
  have h0: analyticOrderAt van 0 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero.2 (Or.inr (by rw [vcj]; exact one_ne_zero)))]
    exact ENat.zero_ne_top
  have s4:= n0.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (ZP 0) (ZP ρ) h0
  intro hm
  have:= Nat.cast_analyticOrderNatAt s4
  rw [hm, Nat.cast_zero, eq_comm, analyticOrderAt_eq_zero] at this
  rcases this with h | h
  · exact h (n0 ρ (ZP _))
  · exact h hρ
theorem vej: Countable {ρ : ℂ // van ρ = 0} := by
  have hs:= (vcM vbs (by rw [vcj]; exact one_ne_zero)
    vek).1 1 ZX
  rw [← Set.countable_univ_iff]
  convert hs.countable_support
  symm
  rw [Function.support_eq_univ]
  intro ρ
  have hm:= veB ρ.2
  have k4: (ρ : ℂ) ≠ 0:= λ h ↦ (vbJ ρ.2).1.ne' (by simp [h])
  have: 0 < ‖(ρ : ℂ)‖ := Qj.2 k4
  positivity
theorem vfk (s: ℂ) :
    vaR (1: DirichletCharacter ℂ 1) s
      = -(1 / 2) * (Real.log Real.pi: ℂ) + (1 / 2) * digamma (s / 2):= by
  simp [vaR, vbK, DirichletCharacter.Even, Wp (isUnit_of_subsingleton _)]
theorem vcv {s: ℂ} (hs: 1 < s.re) :
    deriv riemannZeta s / riemannZeta s
      = deriv van s / van s - 1 / s - 1 / (s - 1)
          - vaR (1: DirichletCharacter ℂ 1) s:= by
  have r5: 0 < s.re:= by linarith
  have me: s ≠ 0:= λ h ↦ by rw [h] at hs; simp at hs; linarith
  have sx: s ≠ 1:= λ h ↦ by rw [h] at hs; simp at hs
  have b89 : s - 1 ≠ 0:= Qz.mpr sx
  have hζ : riemannZeta s ≠ 0:= riemannZeta_ne_zero_of_one_le_re hs.le
  have hγ : Gammaℝ s ≠ 0:= Gammaℝ_ne_zero_of_re_pos r5
  have dm: van =ᶠ[nhds s] λ w ↦ w * (w - 1) * (Gammaℝ w * riemannZeta w):= by
    filter_upwards [(isOpen_lt Qd ZI).mem_nhds
      (show s ∈ {w: ℂ | 1 < w.re} from hs)] with w hw
    have k6: w ≠ 0:= λ h ↦ by rw [h] at hw; simp at hw; linarith
    have i4: w ≠ 1:= λ h ↦ by rw [h] at hw; simp at hw
    rw [vgV k6 i4, riemannZeta_def_of_ne_zero k6,
      mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]
  have hp: HasDerivAt (λ w: ℂ ↦ w * (w - 1)) (1 * (s - 1) + s * 1) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
  have hd:= hp.fun_mul ((StepAAux.hasDerivAt_Gammaℝ r5).fun_mul
    (differentiableAt_riemannZeta sx).hasDerivAt)
  rw [dm.deriv_eq, hd.deriv, dm.eq_of_nhds, vfk]
  field_simp
  ring
end Erdos985.Analytic.PrincipalAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory IdentityAux
theorem vbJ {ρ : ℂ} (hρ : van ρ = 0): 0 < ρ.re ∧ ρ.re < 1 :=
  PrincipalAux.vbJ hρ
theorem vgr (x: ℕ) (hx: 1 ≤ x) :
    (((∑ n ∈ Finset.range x, (Λ n: ℝ) * (1 - (n: ℝ) / x): ℝ)): ℂ)
      = (∑' ρ : {ρ : ℂ // van ρ = 0}, (analyticOrderNatAt van ρ : ℂ) * vcY x ρ)
        + vbi (1: DirichletCharacter ℂ 1) x
        + ((x: ℂ) / 2 + (Real.log x: ℂ) - 7 / 2 + 3 / (x: ℂ))
        - (1 - 1 / (x: ℂ)) * (deriv riemannZeta 2 / riemannZeta 2):= by
  classical
  set G:= vaR (1: DirichletCharacter ℂ 1) with hG
  set D: ℂ → ℂ := λ z ↦ deriv van z / van z with hD
  set m: {ρ : ℂ // van ρ = 0} → ℂ := λ ρ ↦ (analyticOrderNatAt van ρ : ℂ) with hm
  set c2: ℂ := deriv riemannZeta 2 / riemannZeta 2 with hc2
  have:= PrincipalAux.vej
  have a2: (0: ℝ) < x:= by exact_mod_cast hx
  have g0: (1: ℝ) ≤ x:= by exact_mod_cast hx
  have r6: (2 * (Real.pi: ℂ)) ≠ 0 :=
    QL Xs (ofReal_ne_zero.2 Zq.ne')
  have av: ∀ t: ℝ, ((2: ℂ) + t * I).re = 2:= λ t ↦ by simp
  have w6: Continuous λ t: ℝ ↦ (2: ℂ) + t * I :=
    Qd.add (continuous_ofReal.mul Qd)
  have rd: Differentiable ℂ van:= vbs
  have jr: ∀ z: ℂ, 1 ≤ z.re → van z ≠ 0:= λ z hz h ↦ by
    linarith [(vbJ h).2]
  obtain ⟨sh, b, hb⟩ := vcM rd (by rw [vcj]; exact one_ne_zero)
    vek
  have w3: ∀ ρ : {ρ : ℂ // van ρ = 0}, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
    λ ρ ↦ vbJ ρ.2
  let F: {ρ : ℂ // van ρ = 0} → ℝ → ℂ := λ ρ t ↦ m ρ * vbC x ρ t
  have q3: ∀ ρ, Integrable (F ρ):= λ ρ ↦
    (veL a2 (by linarith [w3 ρ])).const_mul _
  obtain ⟨C, wa, hC⟩ := vfu
  have w0:     Summable λ ρ ↦ ∫ t, ‖F ρ t‖ := by
    refine QE (λ _ ↦ Z1 λ _ ↦ norm_nonneg _)
      (λ ρ ↦ ?_) ((sh (1 / 2) (by norm_num)).mul_left (C * (x: ℝ) ^ (2: ℝ)))
    have k4: (ρ : ℂ) ≠ 0:= λ h ↦ (w3 ρ).1.ne' (by simp [h])
    simp only [F, m, norm_mul, Complex.norm_natCast, integral_const_mul]
    calc (analyticOrderNatAt van ρ : ℝ) * ∫ t, ‖vbC x ρ t‖
        ≤ (analyticOrderNatAt van ρ : ℝ) *
            (C * (x: ℝ) ^ (2: ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2: ℝ)) :=
          Qa (hC x a2 ρ (w3 ρ).2 k4) (Qi _)
      _ = _:= by ring
  have z4: ∀ t: ℝ, HasSum (λ ρ ↦ F ρ t) ((D ((2: ℂ) + t * I) - D 2) * kern x t):= by
    intro t
    obtain ⟨h1s, h1e⟩ := hb ((2: ℂ) + t * I) (jr _ (by rw [av]; norm_num))
    obtain ⟨h2s, h2e⟩ := hb 2 (jr _ (by norm_num))
    have:= (h1s.hasSum.sub h2s.hasSum).mul_right (kern x t)
    convert this using 1
    all_goals try with_reducible_and_instances rfl
    · funext ρ
      simp only [F, m, vbC]
      ring
    · simp only [hD]
      rw [h1e, h2e]
      ring
  have qs: Continuous λ t: ℝ ↦ D ((2: ℂ) + t * I):= by
    have ut: Continuous (deriv van):= (rd.contDiff (n:= 1)).continuous_deriv le_rfl
    exact (ut.comp w6).div (rd.continuous.comp w6)
      (λ t ↦ jr _ (by simp))
  have q9: Integrable λ t: ℝ ↦ (D ((2: ℂ) + t * I) - D 2) * kern x t :=
    vgD
      ((qs.sub Qd).aestronglyMeasurable.mul (vbQ a2).1)
      q3 w0 z4
  have cj:           ∫ t: ℝ, (D ((2: ℂ) + t * I) - D 2) * kern x t
      = ∑' ρ : {ρ : ℂ // van ρ = 0}, m ρ * (-(2 * Real.pi) * vcY x ρ):= by
    rw [show (λ t: ℝ ↦ (D ((2: ℂ) + t * I) - D 2) * kern x t)
        = λ t ↦ ∑' ρ, F ρ t from funext λ t ↦ (z4 t).tsum_eq.symm,
      ← Zu q3 w0]
    refine Z4 λ ρ ↦ ?_
    have k4: (ρ : ℂ) ≠ 0:= λ h ↦ (w3 ρ).1.ne' (by simp [h])
    have da: (ρ : ℂ) ≠ -1:= λ h ↦ by
      have:= (w3 ρ).1; rw [h] at this; norm_num at this
    simp only [F]
    rw [integral_const_mul, vho x hx (by linarith [w3 ρ]) k4 da]
  set a: ℕ → ℂ := λ n ↦ ((Λ n: ℝ): ℂ) with ha
  have ve: Summable λ n: ℕ ↦ ‖a n‖ / (n: ℝ) ^ (2: ℝ):= by
    have hs:= (LSeriesSummable_vonMangoldt (s:= 2) (by norm_num)).norm
    refine hs.congr λ n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases X4 n 0 with rfl | hn
    · simp
    · simp [hn, a]
  have hP:= PerronKernel.vhU a 2 QZ ve x hx
  simp only [ofReal_ofNat] at hP
  have hLS: ∀ z: ℂ, 1 < z.re → LSeries a z = -(D z - 1 / z - 1 / (z - 1) - G z):= λ z hz ↦ by
    have h1:= LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz
    change LSeries a z = _ at h1
    rw [h1, neg_div, PrincipalAux.vcv hz]
  have a69 : c2 = D 2 - 1 / 2 - 1 / (2 - 1) - G 2 :=
    PrincipalAux.vcv (by norm_num)
  set H: ℝ → ℂ := λ t ↦ LSeries a ((2: ℂ) + t * I) * (x: ℂ) ^ ((2: ℂ) + t * I)
    / (((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1)) with hH
  have og: ∀ t: ℝ, H t = LSeries a ((2: ℂ) + t * I) * kern x t:= λ t ↦ by
    simp only [hH, kern, ofReal_natCast]
    ring
  have v9:     Integrable H:= by
    have o0: LSeries.abscissaOfAbsConv a < ((2: ℝ): EReal):= by
      refine Q3 (LSeriesSummable.abscissaOfAbsConv_le
        (LSeriesSummable_vonMangoldt (s:= (3 / 2: ℂ)) (by norm_num))) ?_
      have: (3 / 2: ℂ).re = 3 / 2:= by norm_num
      rw [this]
      exact EReal.coe_lt_coe_iff.2 (by norm_num)
    have b4: Continuous λ t: ℝ ↦ LSeries a ((2: ℂ) + t * I) :=
      (LSeries_differentiableOn a).continuousOn.comp_continuous w6
        (λ t ↦ by simp only [Set.mem_ofPred_eq, av]; exact_mod_cast o0)
    set B:= ∑' n, ‖LSeries.term a 2 n‖
    have uy:  ∀ t: ℝ, ‖LSeries a ((2: ℂ) + t * I)‖ ≤ B:= λ t ↦ by
      have hs2:= (LSeriesSummable_vonMangoldt (s:= 2) (by norm_num)).norm
      have i8: (λ n ↦ ‖LSeries.term a ((2: ℂ) + t * I) n‖)
          = λ n ↦ ‖LSeries.term a 2 n‖ := by
        funext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, av]; simp
      calc ‖LSeries a ((2: ℂ) + t * I)‖ ≤ ∑' n, ‖LSeries.term a ((2: ℂ) + t * I) n‖ :=
            XG (by rw [i8]; exact hs2)
        _ = B:= by rw [i8]
    have: H = λ t: ℝ ↦ LSeries a ((2: ℂ) + t * I) * kern x t:= funext og
    rw [this]
    refine Xr ((vbQ a2).norm.const_mul B)
      (b4.aestronglyMeasurable.mul (vbQ a2).1)
      (Qe λ t ↦ ?_)
    rw [norm_mul]
    exact Qb (uy t) (norm_nonneg _)
  set P0: ℝ → ℂ := λ t ↦ ((x: ℝ): ℂ) ^ ((2: ℂ) + t * I) /
    (((2: ℂ) + t * I - 0) * ((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1)) with ds
  have y4: Integrable P0:= by
    have:= vdy (x: ℝ) 2 a2 QZ 0 (by simp)
    simp only [ofReal_ofNat] at this
    exact this
  have ci: ∫ t, P0 t = 2 * Real.pi * ((Real.log x: ℂ) - 1 + (x: ℂ) ^ (-1: ℂ)):= by
    have h:= veJ (x: ℝ) 2 g0 QZ 0 rfl
    simp only [ofReal_ofNat, ofReal_natCast] at h
    rw [← h, ← mul_assoc, Z5 r6, one_mul]
    simp [ds]
  have dr: Integrable (vcy x 1):= vdI a2 (by norm_num)
  have ch: ∫ t, vcy x 1 t
      = 2 * Real.pi * ((x: ℂ) ^ (1: ℂ) / (1 * (1 + 1)) - 1 / 1 + (x: ℂ) ^ (-1: ℂ) / (1 + 1)):= by
    have h:= veO (x: ℝ) 2 g0 QZ 1 (by norm_num) one_ne_zero (by norm_num)
    simp only [ofReal_ofNat, ofReal_natCast] at h
    rw [← h, ← mul_assoc, Z5 r6, one_mul]
    simp [vcy]
  have hF2: (λ t: ℝ ↦ (G ((2: ℂ) + t * I) - G 2) * (x: ℂ) ^ ((2: ℂ) + t * I)
      / (((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1)))
      = λ   t: ℝ ↦  H t + (D ((2: ℂ) + t * I) - D 2) * kern x t - P0 t - vcy x 1 t
          + (c2 + 3 / 2) * kern x t:= by
    funext t
    have hz: 1 < ((2: ℂ) + t * I).re:= by rw [av]; norm_num
    have h0:= vgM t
    have h1:= ves t
    have h2:= vfj (ρ := 1) (by norm_num) t
    rw [og, hLS _ hz, a69]
    simp only [kern, vcy, ds, ofReal_natCast, sub_zero]
    field_simp
    ring
  have tu:     vbi (1: DirichletCharacter ℂ 1) x = (1 / (2 * Real.pi): ℂ) *
      ((∫ t, H t) + (∫ t: ℝ, (D ((2: ℂ) + t * I) - D 2) * kern x t)
        - (∫ t, P0 t) - (∫ t, vcy x 1 t) + (c2 + 3 / 2) * ∫ t, kern x t):= by
    unfold vbi
    rw [← hG, hF2, integral_add _ ((vbQ a2).const_mul _),
      Wi _ dr, Wi _ y4, integral_add v9 q9,
      integral_const_mul]
    · exact v9.add q9
    · exact (v9.add q9).sub y4
    · exact ((v9.add q9).sub y4).sub dr
  have zk: (((∑ n ∈ Finset.range x, (Λ n: ℝ) * (1 - (n: ℝ) / x): ℝ)): ℂ)
      = ∑ n ∈ Finset.Ioo 0 x, a n * (1 - (n: ℂ) / x):= by
    push_cast
    symm
    refine Finset.sum_subset (λ n hn ↦ ?_) λ n hn r8 ↦ ?_
    · rw [Finset.mem_Ioo] at hn; rw [Zn]; omega
    · have: n = 0:= by rw [Finset.mem_Ioo] at r8; rw [Zn] at hn; omega
      subst this
      simp [a]
  have vb : (((∑ n ∈ Finset.range x, (Λ n: ℝ) * (1 - (n: ℝ) / x): ℝ)): ℂ)
      = (1 / (2 * Real.pi): ℂ) * ∫ t, H t:= by
    rw [zk, hP]
  have hK:= vgI g0
  have u6: ∑' ρ : {ρ : ℂ // van ρ = 0}, m ρ * (-(2 * Real.pi) * vcY x ρ)
      = -(2 * Real.pi) * ∑' ρ : {ρ : ℂ // van ρ = 0}, m ρ * vcY x ρ := by
    rw [← QK]
    exact Z4 λ ρ ↦ by ring
  rw [tu, vb, cj, u6, hK, ci, ch]
  simp only [ofReal_natCast, cpow_one, cpow_neg_one]
  have hxc: (x: ℂ) ≠ 0:= by exact_mod_cast a2.ne'
  field_simp
  ring
end Erdos985.Analytic
end
section
open Complex MeasureTheory Filter Topology ArithmeticFunction
namespace Erdos985.Analytic.PrincipalAux
open BoundsAux
theorem vgN (x: ℝ) (hx: 1 ≤ x) :
    Summable (λ k: ℕ ↦ tau x (2 * k)) ∧
      1 - 3 / (2 * x) ≤ ∑' k: ℕ, tau x (2 * k) + Real.log x ∧
      ∑' k: ℕ, tau x (2 * k) + Real.log x ≤ 1:= by
  have ns: ∀ k: ℕ, tau x (2 * (k + 1)) ≤
      (3 * (1 / x) - 1) / 2 * (1 / (((k: ℝ) + 1) * ((k: ℝ) + 2))):= λ k ↦
    vhB x hx k
  have i3: ∀ k: ℕ, -(1 / 2) * (1 / (((k: ℝ) + 1) * ((k: ℝ) + 2))) ≤ tau x (2 * (k + 1)) :=
    λ k ↦ vjg x hx k (2 * (k + 1)) le_rfl
  have hS: Summable (λ k: ℕ ↦ tau x (2 * k)):= by
    simpa using (vih x hx 0 (by norm_num)).1
  have hg: Summable (λ k: ℕ ↦ tau x (2 * (k + 1))) :=
    (Zg (f:= λ k: ℕ ↦ tau x (2 * k)) 1).mpr hS
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have a4: ∑' k: ℕ, tau x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2:= by
    have:= Zv ns hg (vdh.summable.mul_left _)
    rwa [QK, vdh.tsum_eq, mul_one] at this
  have bo: -(1 / 2) ≤ ∑' k: ℕ, tau x (2 * (k + 1)):= by
    have:= Zv i3 (vdh.summable.mul_left _) hg
    rwa [QK, vdh.tsum_eq, mul_one] at this
  have h0: tau x (2 * 0) = (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x):= by simp [tau]
  rw [h0]
  have e: 3 / (2 * x) = 3 / 2 * (1 / x):= by field_simp
  rw [e]
  constructor <;> linarith
theorem vgx {N: ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x: ℕ)
    (hx: 1 ≤ x) :
    vbi χ x = ((∑' k: ℕ, tau x (2 * k + vbK χ): ℝ): ℂ):= by
  obtain ⟨C, wa, hC⟩ := vcQ (δ := 1) (θ := 1 / 2) ZX
    (by norm_num) (by norm_num)
  have a2: (0: ℝ) < x:= by exact_mod_cast hx
  have c4: ∀ t: ℝ, (vaR χ (2 + t * I) - vaR χ 2) *
      (x: ℂ) ^ ((2: ℂ) + t * I) / (((2: ℂ) + t * I) * ((2: ℂ) + t * I + 1)) =
      ∑' k: ℕ, vdx x (2 * k + vbK χ) t:= by
    intro t
    have hs: 1 < ((2: ℂ) + t * I).re:= by simp
    exact (((vgE χ hs).mul_right _).div_const _).tsum_eq.symm
  have a5:    ∀ m: ℕ, ∫ t, ‖vdx x m t‖ ≤
      C * (x: ℝ) ^ (2: ℝ) * ((1 + (m: ℝ)) ^ (-(1 / 2: ℝ)) / (2 + m)):= by
    intro m
    obtain ⟨hQi, hQb⟩ := hC x 2 a2 QZ (-(m: ℂ)) (by
      simp only [neg_re, natCast_re]; norm_num; linarith [(m.cast_nonneg: (0: ℝ) ≤ m)])
    simp only [ofReal_natCast, ofReal_ofNat, norm_neg, Complex.norm_natCast] at hQi hQb
    calc ∫ t: ℝ, ‖vdx x m t‖ ≤ ∫ t: ℝ, 1 / (2 + (m: ℝ)) * ‖(x: ℂ) ^ ((2: ℂ) + t * I) /
          (((2: ℂ) + t * I - -(m: ℂ)) * ((2: ℂ) + t * I + 1))‖ :=
          integral_mono (vfK x hx m).norm (hQi.norm.const_mul _)
            (λ t ↦ viG x m t)
      _ = 1 / (2 + (m: ℝ)) * ∫ t: ℝ, ‖(x: ℂ) ^ ((2: ℂ) + t * I) /
          (((2: ℂ) + t * I - -(m: ℂ)) * ((2: ℂ) + t * I + 1))‖ := integral_const_mul _ _
      _ ≤ 1 / (2 + (m: ℝ)) * (C * (x: ℝ) ^ (2: ℝ) * (1 + (m: ℝ)) ^ (-(1 / 2: ℝ))):= by
          gcongr
      _ = _:= by ring
  have xb: Summable (λ k: ℕ ↦ ∫ t, ‖vdx x (2 * k + vbK χ) t‖):= by
    refine QE (λ k ↦ Z1 (λ t ↦ norm_nonneg _))
      (λ k ↦ (a5 _).trans ?_) (vhV.mul_left (C * (x: ℝ) ^ (2: ℝ)))
    gcongr
    exact viX k _ (by omega)
  have hgp: vbi χ x = (1 / (2 * Real.pi): ℂ) *
      ∫ t: ℝ, ∑' k: ℕ, vdx x (2 * k + vbK χ) t:= by
    unfold vbi
    congr 1
    congr 1
    funext t
    exact c4 t
  rw [hgp, ← Zu (λ k ↦ vfK x hx _) xb,
    ← QK]
  simp_rw [vik x hx]
  rw [← Complex.ofReal_tsum]
lemma viW: vbK (1: DirichletCharacter ℂ 1) = 0:= by
  simp [vbK, DirichletCharacter.Even, Wp (isUnit_of_subsingleton _)]
theorem vgC (x: ℕ) (hx: 1 ≤ x) :
    (vbi (1: DirichletCharacter ℂ 1) x).im = 0 ∧
    1 - 3 / (2 * (x: ℝ)) ≤ (vbi (1: DirichletCharacter ℂ 1) x).re + Real.log x ∧
    (vbi (1: DirichletCharacter ℂ 1) x).re + Real.log x ≤ 1:= by
  rw [vgx _ x hx, viW]
  simp only [add_zero, Complex.ofReal_im, Complex.ofReal_re, true_and]
  have g0: (1: ℝ) ≤ x:= by exact_mod_cast hx
  exact (vgN x g0).2
theorem vfL :
    (deriv riemannZeta 2 / riemannZeta 2).im = 0 ∧
    -0.6 ≤ (deriv riemannZeta 2 / riemannZeta 2).re ∧
      (deriv riemannZeta 2 / riemannZeta 2).re ≤ 0:= by
  have key:= LSeries_vonMangoldt_eq_deriv_riemannZeta_div re2
  have e: deriv riemannZeta 2 / riemannZeta 2
      = -((∑' n: ℕ, (Λ n: ℝ) / (n: ℝ) ^ 2: ℝ): ℂ):= by
    rw [← veV (λ n ↦ (Λ n: ℝ)), key]; ring
  rw [e]
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.neg_re, Complex.ofReal_re,
    true_and]
  have hS:= vjv
  have h0: 0 ≤ ∑' n: ℕ, (Λ n: ℝ) / (n: ℝ) ^ 2 :=
    Zb λ n ↦ QD vonMangoldt_nonneg (by positivity)
  constructor <;> linarith
end Erdos985.Analytic.PrincipalAux
end
section
open Real Filter Topology
namespace Erdos985.Analytic.PrincipalAux
lemma vhb {a: ℝ} (ha: 0 < a) :
    2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 ≤ log (1 + a⁻¹):= by
  have h:= hasSum_log_one_add_inv ha
  have a4:= sum_le_hasSum (Finset.range 2) (λ k _ ↦ by positivity) h
  simp only [QB, XQ] at a4
  norm_num at a4
  simpa [one_div, inv_pow] using a4
lemma vjd {a: ℝ} (ha: 0 < a) :
    1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2)
      ≤ log (1 + a⁻¹):= by
  refine Qc ?_ (vhb ha)
  rw [← QX]
  have e: 2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 -
      (1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2))
      = (4 * a ^ 2 + 2 * a + 1) * (4 * a ^ 2 + 6 * a + 3) /
        (24 * a ^ 2 * (a + 1) ^ 2 * (2 * a + 1) ^ 3):= by
    field_simp
    ring
  rw [e]
  positivity
noncomputable def vgZ (m: ℕ): ℝ :=
  (harmonic (m + 1): ℝ) - log ((m + 1: ℕ): ℝ) - (1 / 2) / ((m + 1: ℕ): ℝ)
    + (1 / 8) / ((m + 1: ℕ): ℝ) ^ 2
lemma viT: Antitone vgZ:= by
  refine antitone_nat_of_succ_le (λ m ↦ ?_)
  have ha: (0: ℝ) < (m + 1: ℕ):= by positivity
  have key:= vjd ha
  have b2: log (((m + 1 + 1: ℕ): ℝ)) =
      log ((m + 1: ℕ): ℝ) + log (1 + ((m + 1: ℕ): ℝ)⁻¹):= by
    rw [← log_mul ha.ne' (by positivity)]
    congr 1
    field_simp
    push_cast
    ring
  simp only [vgZ]
  rw [b2, harmonic_succ (m + 1)]
  push_cast at key ⊢
  have: (1: ℝ) / (2 * (m + 1)) + 1 / (2 * (m + 1 + 1)) + 1 / (8 * (m + 1 + 1) ^ 2)
      - 1 / (8 * (m + 1) ^ 2) =
      ((m: ℝ) + 1 + 1)⁻¹ + 1 / 2 / (m + 1) - 1 / 2 / (m + 1 + 1)
        + 1 / 8 / (m + 1 + 1) ^ 2 - 1 / 8 / (m + 1) ^ 2:= by
    field_simp; ring
  linarith
lemma vii: Tendsto vgZ atTop (𝓝 eulerMascheroniConstant):= by
  have h1: Tendsto (λ n: ℕ ↦ (harmonic n: ℝ) - log n - (1 / 2) / n + (1 / 8) / (n: ℝ) ^ 2)
      atTop (𝓝 (eulerMascheroniConstant - 0 + 0)):= by
    refine (XZ.sub (tendsto_const_div_atTop_nhds_zero_nat _)).add ?_
    have:= (tendsto_const_div_atTop_nhds_zero_nat (1 / 8: ℝ)).comp
      (tendsto_pow_atTop (α := ℕ) (n:= 2) (by norm_num))
    refine this.congr (λ n ↦ ?_)
    simp
  rw [sub_zero, add_zero] at h1
  exact (tendsto_add_atTop_iff_nat 1).mpr h1
lemma vjf (m: ℕ): eulerMascheroniConstant ≤ vgZ m :=
  viT.le_of_tendsto vii m
lemma vfc: eulerMascheroniConstant < 0.5774:= by
  refine Q3 (vjf 15) ?_
  have hH: (harmonic 16: ℝ) = 2436559 / 720720:= by
    norm_num [harmonic, QB]
  have hl: log ((16: ℕ): ℝ) = 4 * log 2:= by
    rw [show ((16: ℕ): ℝ) = 2 ^ 4 by norm_num, Qn]; norm_num
  simp only [vgZ]
  norm_num only [Nat.reduceAdd] at hH hl ⊢
  rw [hH, hl]
  linarith [log_two_gt_d9]
lemma vhQ: (1.144: ℝ) < Real.log Real.pi:= by
  rw [XJ Zq]
  have h1: Real.exp 1.144 = Real.exp 1 * Real.exp 0.144:= by
    rw [← Real.exp_add]; norm_num
  have h2:= Real.exp_bound' (x:= 0.144) (by norm_num) (by norm_num) (n:= 4) (by norm_num)
  simp [QB, Nat.factorial] at h2
  rw [h1]
  have h3:= Real.exp_one_lt_d9
  have h4:= Real.pi_gt_d4
  have h5: 0 < Real.exp 0.144:= QF _
  nlinarith
lemma vfx: 2 + eulerMascheroniConstant - Real.log (4 * Real.pi) < 1 / 20:= by
  rw [Qu (by norm_num) Zq.ne', show (4: ℝ) = 2 ^ 2 by norm_num, Qn]
  have:= vfc
  have:= vhQ
  have:= log_two_gt_d9
  push_cast
  linarith
end Erdos985.Analytic.PrincipalAux
end
section
open Complex
namespace Erdos985.Analytic.PrincipalAux
theorem vip (s: ℂ): van (1 - s) = van s:= by
  simp only [van, completedRiemannZeta₀_one_sub]
  ring
theorem vfm (s: ℂ) :
    HasDerivAt van ((1 * (s - 1) + s * 1) * completedRiemannZeta₀ s
      + s * (s - 1) * deriv completedRiemannZeta₀ s) s:= by
  have h:= (((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).mul
    (differentiable_completedZeta₀ s).hasDerivAt).add_const 1
  exact h
theorem vfn: deriv van 0 = -completedRiemannZeta₀ 0:= by
  rw [(vfm 0).deriv]; ring
theorem vhM: deriv van 1 = completedRiemannZeta₀ 1:= by
  rw [(vfm 1).deriv]; ring
theorem vbX :
    (2 * completedRiemannZeta₀ 1).re = 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi):= by
  rw [completedRiemannZeta₀_one]
  have e: Complex.log (4 * (Real.pi: ℂ)) = ((Real.log (4 * Real.pi): ℝ): ℂ):= by
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  rw [e]
  simp
  ring
end Erdos985.Analytic.PrincipalAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction
theorem veM (x: ℕ) (hx: 1 ≤ x) :
    (vbi (1: DirichletCharacter ℂ 1) x).im = 0 ∧
    1 - 3 / (2 * (x: ℝ)) ≤ (vbi (1: DirichletCharacter ℂ 1) x).re + Real.log x ∧
    (vbi (1: DirichletCharacter ℂ 1) x).re + Real.log x ≤ 1:= by
  exact PrincipalAux.vgC x hx
theorem vdX :
    (deriv riemannZeta 2 / riemannZeta 2).im = 0 ∧
    -0.6 ≤ (deriv riemannZeta 2 / riemannZeta 2).re ∧ (deriv riemannZeta 2 / riemannZeta 2).re ≤ 0:= by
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
abbrev vaF:= {ρ : ℂ // van ρ = 0}
instance: Countable vaF:= vej
noncomputable def mult (ρ : vaF): ℝ := (analyticOrderNatAt van (ρ : ℂ): ℝ)
lemma vaJ (ρ : vaF): 0 ≤ mult ρ := Qi _
lemma one_le_mult (ρ : vaF): 1 ≤ mult ρ := by
  unfold mult
  exact_mod_cast XM.mpr (veB ρ.2)
theorem vfs {s: ℝ} (hs: 1 < s) :
    (deriv riemannZeta (s: ℂ) / riemannZeta (s: ℂ)).im = 0 ∧
      (deriv riemannZeta (s: ℂ) / riemannZeta (s: ℂ)).re ≤ 0:= by
  have dd : 1 < (s: ℂ).re:= by simpa using hs
  have key:= LSeries_vonMangoldt_eq_deriv_riemannZeta_div dd
  have e7: ∀ n: ℕ, LSeries.term (λ n ↦ (Λ n: ℂ)) (s: ℂ) n
      = (((Λ n: ℝ) / (n: ℝ) ^ s: ℝ): ℂ):= by
    intro n
    rcases X4 n 0 with rfl | hn
    · simp
    · rw [ZJ hn, Complex.ofReal_div, Complex.ofReal_cpow (Qi n)]
      push_cast; rfl
  have hL: LSeries (λ n ↦ (Λ n: ℂ)) (s: ℂ)
      = ((∑' n: ℕ, (Λ n: ℝ) / (n: ℝ) ^ s: ℝ): ℂ):= by
    rw [LSeries, Complex.ofReal_tsum]; exact Z4 e7
  have e: deriv riemannZeta (s: ℂ) / riemannZeta (s: ℂ)
      = -((∑' n: ℕ, (Λ n: ℝ) / (n: ℝ) ^ s: ℝ): ℂ):= by
    rw [← hL, key]; ring
  rw [e]
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.neg_re, Complex.ofReal_re,
    true_and, neg_nonpos]
  exact Zb λ n ↦ QD vonMangoldt_nonneg (by positivity)
theorem vig {a: ℝ} (ha: 2 ≤ a) :
    (deriv van ((a + 1 / 2: ℝ): ℂ) / van ((a + 1 / 2: ℝ): ℂ)).re
      ≤ Real.log a / 2 - Real.log (2 * Real.pi) / 2 + 12 / 5 / a:= by
  set s: ℝ := a + 1 / 2 with nu
  have u8: 1 < s:= by linarith
  have a30 : 1 < (s: ℂ).re:= by simpa using u8
  have e:= vcv a30
  have hD: deriv van (s: ℂ) / van (s: ℂ) = deriv riemannZeta (s: ℂ) / riemannZeta (s: ℂ)
      + 1 / (s: ℂ) + 1 / ((s: ℂ) - 1) + vaR (1: DirichletCharacter ℂ 1) (s: ℂ):= by
    rw [e]; ring
  rw [hD, vfk]
  have hdg: digamma ((s: ℂ) / 2) = ((BoundsAux.rD (s / 2): ℝ): ℂ):= by
    rw [show (s: ℂ) / 2 = ((s / 2: ℝ): ℂ) by push_cast; ring]
    exact BoundsAux.veS (by linarith)
  have hrD:= (BoundsAux.veX (x:= s / 2) (by linarith)).2
  obtain ⟨-, hz⟩ := vfs u8
  rw [hdg]
  have e1: (1 / (s: ℂ)).re = 1 / s:= by
    rw [show (1 / (s: ℂ)) = ((1 / s: ℝ): ℂ) by push_cast; ring, ofReal_re]
  have e2: (1 / ((s: ℂ) - 1)).re = 1 / (s - 1):= by
    rw [show (1 / ((s: ℂ) - 1)) = ((1 / (s - 1): ℝ): ℂ) by push_cast; ring, ofReal_re]
  have e3: (-(1 / 2) * ((Real.log Real.pi: ℝ): ℂ) + 1 / 2 * ((BoundsAux.rD (s / 2): ℝ): ℂ)).re
      = -(1 / 2) * Real.log Real.pi + 1 / 2 * BoundsAux.rD (s / 2):= by
    rw [show (-(1 / 2) * ((Real.log Real.pi: ℝ): ℂ) + 1 / 2 * ((BoundsAux.rD (s / 2): ℝ): ℂ))
      = (((-(1 / 2) * Real.log Real.pi + 1 / 2 * BoundsAux.rD (s / 2)): ℝ): ℂ) by push_cast; ring,
      ofReal_re]
  rw [add_re, add_re, add_re, e1, e2, e3]
  have f5: 0 < a:= by linarith
  have yg: Real.log (s / 2) = Real.log s - Real.log 2 :=
    Zs (by linarith) (by norm_num)
  have hls: Real.log s ≤ Real.log a + 1 / (2 * a):= by
    have h:= Q9 (show 0 < s / a by positivity)
    rw [Zs (by linarith) f5.ne'] at h
    have: s / a - 1 = 1 / (2 * a):= by rw [nu]; field_simp; ring
    linarith
  have r6: Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Qu (by norm_num) Zq.ne'
  have hfr: 1 / s + 1 / (s - 1) + 1 / (4 * a) ≤ 12 / 5 / a:= by
    rw [nu, div_add_div _ _ (by linarith) (by linarith), div_add_div _ _ (by positivity)
      (by positivity), div_le_div_iff₀ (by positivity) f5]
    nlinarith [Xy f5 f5, Xy (Xy f5 f5) f5]
  have: 1 / (2 * a) / 2 = 1 / (4 * a):= by field_simp; ring
  nlinarith
end Schoenfeld
end

namespace ZM
open Finset Real

/-- Adjacent scales have a rational difference dominated by the sampled kernel. -/
theorem single (s z: ℝ) (hs: 0 < s) (hz: 0 < z) :
    1 / (z^5 + 5/6*s^5) - 1 / (z^5 + 5/6*(7/5*s)^5) ≤
      s^3 / (s^8+z^8):= by
  have poly: 0 ≤ z^5 + 5*s^5 - 11/3*s^2*z^3:= by
    have he: z^5 + 5*s^5 - 11/3*s^2*z^3 =
        5*(s-2/3*z)^2*(s^3 + 4/3*s^2*z + 4/3*s*z^2 + 4/9*z^3) +
        1/81*z^5 + 1/27*s^2*z^3:= by ring
    rw [he]
    positivity
  field_simp
  linarith only [Qm (by positivity: 0 ≤ s^3*z^5) poly,
    show 0 ≤ s^13 by positivity,show 0 ≤ s^5*z^8 by positivity,
    show 0 ≤ s^8*z^5 by positivity,show 0 ≤ s^3*z^10 by positivity,
    Qm (by positivity: 0 ≤ z^5) poly,show 0 ≤ s^10 by positivity,
    show 0 ≤ s^2*z^8 by positivity, show 0 ≤ s^5*z^5 by positivity]

theorem initial (z: ℝ) (hz: 0 < z) :
    1/z^5 ≤ 1/(z^5+5/6*(2:ℝ)^5) + 8/z^8:= by
  have h: 5/6*(2:ℝ)^5*z^3 ≤ 8*(z^5 + 5/6*(2:ℝ)^5):= by
    rcases Zo z 2 with h|h
    · linarith only [pow_le_pow_left₀ hz.le h 3, show 0 ≤ z^5 by positivity]
    · have hh:= Qb (pow_le_pow_left₀ (by norm_num: (0:ℝ)≤2) h 2)
        (by positivity: 0 ≤ z^3)
      linarith only [hh,show 0 ≤ z^3 by positivity]
  field_simp
  linarith only [h,Qa h (show 0 ≤ z^5 by positivity)]

noncomputable def bound (s: ℝ):= (147/40)*(2*log s + 43/40)/s

theorem bound_step {s: ℝ} (hs: 2 ≤ s) :
    (21/20)*(2*log s - 27/40)/s + bound (7/5*s) ≤ bound s:= by
  have h0: 0 < s:= by linarith
  have hr: log (7/5) ≤ 7/20:= by
    apply (Z2 (by norm_num)).mpr
    have h:= sum_le_exp_of_nonneg (by norm_num: (0:ℝ) ≤ 7/20) 3
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith
  unfold bound
  rw [log_mul (by norm_num) h0.ne']
  field_simp
  linarith

theorem at_two: bound 2 + 8*(1/19) ≤ 5:= by
  unfold bound
  linarith only [Zd]

variable {ι : Type*}
noncomputable def moment (T: Finset ι) (m z: ι → ℝ) (s: ℝ) :=
    ∑ i ∈ T, m i * (1 / (z i ^ 5 + 5/6*s^5))

theorem sampled (T: Finset ι) (m z: ι → ℝ)
    (hm: ∀ i, 0 ≤ m i) (hz: ∀ i, 0 < z i)
    (h2: ∑ i ∈ T, m i / z i ^ 8 ≤ 1/19)
    (hk: ∀ s: ℝ, 2 ≤ s →
      ∑ i ∈ T, m i * (s^3 / (s^8 + z i ^ 8)) ≤ (21/20)*(2*log s - 27/40)/s) :
    ∑ i ∈ T, m i / z i ^ 5 ≤ 5:= by
  have step (s: ℝ) (hs: 2 ≤ s) (hh: moment T m z (7/5*s) ≤ bound (7/5*s)) :
      moment T m z s ≤ bound s:= by
    have h: moment T m z s - moment T m z (7/5*s) ≤ (21/20)*(2*log s - 27/40)/s:= by
      unfold moment
      rw [← Zz]
      apply Qc _ (hk s hs)
      apply Qt
      intro i _
      rw [← mul_sub]
      exact Qa (single s _ (by linarith) (hz i)) (hm i)
    linarith only [h,hh,bound_step hs]
  have go (n: ℕ) (s: ℝ) (hs: 2 ≤ s) (ht: ∑ i ∈ T, m i ≤ s + n*(4/5:ℝ)) :
      moment T m z s ≤ bound s:= by
    induction n generalizing s with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero] at ht
      have h0: 0 < s:= by linarith
      have h5: s^2 ≤ 5/6*s^5:= by
        have h:= Qa (pow_le_pow_left₀ (by norm_num: (0:ℝ) ≤ 2) hs 3)
          (Qx s)
        linarith only [h, Qx s]
      calc
        _ ≤ (∑ i ∈ T, m i) * (1/s^2):= by
          rw [Wd]
          apply Qt
          intro i _
          apply Qa _ (hm i)
          have hi:= hz i
          exact Qy (by positivity) (by linarith [show 0 ≤ z i ^ 5 by positivity])
        _ ≤ s*(1/s^2):= Qb ht (by positivity)
        _ ≤ _:= by
          unfold bound
          field_simp
          linarith only [Qs (by linarith: 1 ≤ s)]
    | succ n ih =>
      apply step _ hs
      apply ih _ (by linarith)
      rw [Nat.cast_succ] at ht
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ i ∈ T, m i)*2)
  have ha:= go n 2 le_rfl (by linarith [Qi (α:=ℝ) n])
  apply Qc _ at_two
  apply Qc _ (Q6 ha (Qa h2 (by norm_num: (0:ℝ)≤8)))
  unfold moment
  rw [QO,← ZC]
  apply Qt
  intro i _
  have h:= Qa (initial _ (hz i)) (hm i)
  convert h using 1 <;> ring
end ZM

namespace ZM
open Finset Real

theorem point_lo (b y: ℝ) (h: 0 < b ∧ b < 1) :
    1/(1+y^2) ≤ (1-b)/((1-b)^2+y^2)+b/(b^2+y^2):= by
  have vd:= h.1
  have hb1:= XE.mpr h.2
  rw [show 1/(1+y^2) = (1-b)/(1+y^2)+b/(1+y^2) by ring]
  exact Q6 (Q8 hb1.le (by positivity) (by nlinarith))
    (Q8 vd.le (by positivity) (by nlinarith))

theorem point_hi {a b: ℝ} (ha: 16 ≤ a) (h: 0 < b ∧ b < 1) (y: ℝ) :
    a/(a^2 + y^2) ≤ 21/20 * ((a+1/2-b)/((a+1/2-b)^2+y^2)+b/(b^2+y^2)):= by
  have hb:= h.1
  have ht: 0 < a+1/2-b:= by linarith [h.2]
  have bw : 0 < a:= by linarith
  apply Qc _ (Qa
    (Qr (by positivity: 0 ≤ b/(b^2+y^2))) (by norm_num: (0:ℝ)≤21/20))
  rw [← Q0,div_le_div_iff₀ (by positivity) (by positivity)]
  have u: a+1/2-b ≤ 21/20*a:= by linarith
  have v: a ≤ 21/20*(a+1/2-b):= by linarith [h.2]
  linarith only [Qb u (Qm bw.le ht.le),
    Qb v (Qx y)]

theorem log_pi2: 17/10 ≤ log (2*π):= by
  have h:= ZA (show 0 < π/2 by positivity)
  have he: (π/2)⁻¹ ≤ 2/3:= by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [pi_gt_three]
  rw [Zs Xn (by norm_num)] at h
  rw [log_mul (by norm_num) Xn]
  linarith only [h,he,log_two_gt_d9]

theorem rearrange {a: ℝ} (ha: 16 ≤ a) :
    log a / 2 - log (2*π)/2 + 12/5/a + (1:ℝ)/40 ≤ log a/2 - 27/40:= by
  have h: 12/5/a ≤ 3/20:= by rw [div_le_iff₀ (by linarith)]; linarith
  linarith only [h,log_pi2]

noncomputable def root4 (t: ℝ):= exp (log |t|/4)

theorem fourth (y: ℝ) (hy: 0 < |y|): root4 y ^ 8 = y^2:= by
  unfold root4
  rw [← Xp,show (↑(8:ℕ):ℝ)*(log |y|/4) = 2 * log |y| by norm_num;ring,
    two_mul,Real.exp_add,exp_log hy,← Xi,sq_abs]

theorem rational_kernel {s y: ℝ} (hs: 2 ≤ s) (hy: 0 < |y|) :
    (s^3 / (s^8 + root4 y ^ 8)) = (s^4 / ((s^4)^2+y^2)) / s:= by
  have hp: 0 < s:= by linarith
  rw [fourth y hy,← pow_mul]
  norm_num
  field_simp

theorem target_weight (y: ℝ): exp (-(5/4)*Real.log |y|) = 1/(root4 y ^ 5):= by
  unfold root4
  rw [← Xp,one_div,← Real.exp_neg]
  congr 1
  norm_num
  ring
end ZM

namespace ZM
open Complex Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Finset
open scoped Topology

noncomputable def pair (u: ℝ) (p: vaF): ℝ :=
  mult p * ((u-(p:ℂ).re)/((u-(p:ℂ).re)^2+(p:ℂ).im^2)
          + (p:ℂ).re/((p:ℂ).re^2+(p:ℂ).im^2))

theorem paired (u: ℝ) (hu: 1 ≤ u) :
    HasSum (pair u) ((deriv van (u:ℂ)/van (u:ℂ)).re +
      (2+Real.eulerMascheroniConstant-Real.log (4 * Real.pi))/2):= by
  have a2: van 0 ≠ 0:= by rw [vcj]; norm_num
  have rq: van (u:ℂ) ≠ 0:= by
    intro h
    have h' := (Erdos985.Analytic.vbJ h).2
    simp only [ofReal_re] at h'
    exact h'.not_ge hu
  obtain ⟨-, b, H⟩ := vcM vbs a2 vek
  obtain ⟨-, e0⟩ := H 0 a2
  obtain ⟨ss, es⟩ := H (u:ℂ) rq
  have hz: ∀ ρ : vaF, (analyticOrderNatAt van ρ : ℂ) * (1 / (0 - (ρ : ℂ)) + 1 / ρ) = 0:= by
    intro ρ; simp
  simp only [hz, tsum_zero, add_zero, vfn, vcj, div_one] at e0
  have hb: b.re = -((2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2):= by
    have du: completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1:= by
      rw [← completedRiemannZeta₀_one_sub]; norm_num
    have:= vbX
    rw [← e0, du, neg_re]
    rw [show (2 * completedRiemannZeta₀ 1).re = 2 * (completedRiemannZeta₀ 1).re by
      simp [mul_re]] at this
    linarith
  have f4:= Complex.reCLM.hasSum ss.hasSum
  simp only [Complex.reCLM_apply] at f4
  rw [es,add_re,hb,neg_add_eq_sub, ZT]
  refine f4.congr_fun λ p ↦ ?_
  simp only [pair, mult, mul_re,natCast_re,natCast_im,zero_mul,sub_zero,add_re,one_div,
    inv_re,normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,zero_sub]
  ring

theorem pair_nn {u: ℝ} (hu: 1 ≤ u) (p: vaF): 0 ≤ pair u p:= by
  obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.2
  have hp:= vaJ p
  have ht: 0 < u-(p:ℂ).re:= by linarith
  unfold pair
  positivity

theorem mass: HasSum (pair 1) (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)):= by
  have h:= paired 1 le_rfl
  rw [ofReal_one,vfo,div_one,vhM] at h
  have ht:= vbX
  rw [show (2 * completedRiemannZeta₀ 1).re = 2 * (completedRiemannZeta₀ 1).re by
    simp [mul_re]] at ht
  convert h using 1
  linarith only [ht]

theorem primary (p: vaF) :
    mult p / (1+(p:ℂ).im^2) ≤ pair 1 p:= by
  unfold pair
  rw [Xd]
  exact Qa (point_lo _ _ (Erdos985.Analytic.vbJ p.2)) (vaJ p)

theorem ordinate (p: vaF): 19 < (p:ℂ).im^2:= by
  have h:= mass.summable
  have he:= h.le_tsum p (λ q _ ↦ pair_nn le_rfl q)
  rw [mass.tsum_eq] at he
  have ha:= (primary p).trans_lt (he.trans_lt vfx)
  rw [div_lt_iff₀ (by positivity)] at ha
  linarith only [ha,one_le_mult p]

theorem far (p: vaF): 2 ≤ |(p:ℂ).im| := by
  have h:= ordinate p
  nlinarith only [h,sq_abs (p:ℂ).im, Z7 (p:ℂ).im]

theorem quadratic: HasSum (pair 1)
    (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) ∧
    Summable (λ p: vaF ↦ mult p / (p:ℂ).im^2) ∧
    (∑' p: vaF, mult p / (p:ℂ).im^2) ≤ 1/19:= by
  have major:= mass.mul_left (20/19)
  have hp (p: vaF): mult p / (p:ℂ).im^2 ≤ 20/19 * pair 1 p:= by
    apply Qc _ (Qa (primary p) (by norm_num: (0:ℝ) ≤ 20/19))
    have h:= ordinate p
    have hm:= vaJ p
    rw [← Q0,div_le_div_iff₀ (by linarith) (by positivity)]
    linarith only [Qa h.le hm]
  have hq:= QE (λ p ↦ QD (vaJ p) (Qx _)) hp major.summable
  refine ⟨mass,hq, (hq.tsum_le_tsum hp major.summable).trans ?_⟩
  rw [major.tsum_eq]
  linarith only [vfx]

theorem axis (S: Finset vaF) (s: ℝ) (hs: 2 ≤ s) :
    ∑ p ∈ S, mult p * (s^3/(s^8+root4 (p:ℂ).im ^ 8)) ≤
      21/20*(2*Real.log s - 27/40)/s:= by
  have ha: 16 ≤ s^4:= by
    exact (by norm_num: (16:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hs 4)
  have hu: 1 ≤ s^4+1/2:= by linarith
  have r5: 0 < s:= by linarith
  have sum:= paired _ hu
  have c4:= sum.summable.sum_le_tsum S (λ p _ ↦ pair_nn hu p)
  rw [sum.tsum_eq] at c4
  have h1: (∑ p ∈ S, pair (s^4+1/2) p) ≤ 2*Real.log s - 27/40:= by
    apply c4.trans
    have hr:= rearrange ha
    rw [Qn] at hr
    norm_num only [Nat.cast_ofNat] at hr
    have hv:= vig (show 2 ≤ s^4 by linarith)
    rw [Qn] at hv
    norm_num only [Nat.cast_ofNat] at hv
    linarith only [hv, vfx, hr]
  apply Qc _ (Qp
    (Qa h1 (by norm_num: (0:ℝ)≤21/20)) r5.le)
  rw [QO,Finset.sum_div]
  apply Qt
  intro p _
  rw [rational_kernel hs (by linarith only [far p]),← Q0]
  apply Qp _ r5.le
  unfold pair
  rw [mul_left_comm]
  exact Qa (point_hi ha (Erdos985.Analytic.vbJ p.2) _) (vaJ p)

theorem moment_bound (S: Finset vaF) :
    ∑ p ∈ S, mult p * Real.exp (-(5/4)*Real.log |(p:ℂ).im|) ≤ 5:= by
  let z (p: vaF):= root4 (p:ℂ).im
  have h2: ∑ p ∈ S, mult p / z p ^ 8 ≤ 1/19:= by
    have h:= quadratic.2
    apply Qc _ ((h.1.sum_le_tsum S (λ p _ ↦ QD (vaJ p) (Qx _))).trans h.2)
    exact QA (Zx rfl λ p _ ↦ by
      unfold z
      rw [fourth _ (by linarith only [far p])])
  apply Qc _ (sampled S mult z vaJ (λ _ ↦ QF _) h2 (axis S))
  apply Qt
  intro p _
  rw [target_weight]
  unfold z
  exact QA (by ring)
end ZM

namespace ZM
open Complex Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Finset
open scoped Topology

theorem match_zeta {z: ℂ} (hz: 2 ≤ |z.im|) :
    (riemannZeta z = 0 ↔ van z = 0) ∧
    analyticOrderNatAt riemannZeta z = analyticOrderNatAt van z:= by
  have hi: z.im ≠ 0:= by intro h; rw [h,abs_zero] at hz; norm_num at hz
  have h0: z ≠ 0:= λ h ↦ hi (by simp [h])
  have h1: z ≠ 1:= λ h ↦ hi (by simp [h])
  have hg: Gammaℝ z ≠ 0:= by
    intro h
    obtain ⟨n,he⟩ := Gammaℝ_eq_zero_iff.mp h
    apply hi
    rw [he]
    simp
  let g: ℂ → ℂ := λ u ↦ (Gammaℝ u)⁻¹/(u*(u-1))
  have r9: g z ≠ 0:= XU (inv_ne_zero hg) (QL h0 (Qz.mpr h1))
  have ha: AnalyticAt ℂ g z:= by
    have dj : AnalyticAt ℂ (λ u ↦ (Gammaℝ u)⁻¹) z :=
      differentiable_Gammaℝ_inv.differentiableOn.analyticOnNhd isOpen_univ z (ZP _)
    exact dj.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
      (QL h0 (Qz.mpr h1))
  have he: riemannZeta =ᶠ[𝓝 z] g * van:= by
    filter_upwards [We h0,We h1] with u hu f2
    rw [Pi.mul_apply,vgV hu f2,riemannZeta_def_of_ne_zero hu]
    unfold g
    have h: u-1 ≠ 0:= Qz.mpr f2
    field_simp
  constructor
  · rw [he.self_of_nhds,Pi.mul_apply,mul_eq_zero,or_iff_right r9]
  · have n0: AnalyticAt ℂ van z :=
      vbs.differentiableOn.analyticOnNhd isOpen_univ z (ZP _)
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr he,analyticOrderAt_mul ha n0,
      ha.analyticOrderAt_eq_zero.mpr r9, zero_add]
end ZM
namespace ZM
open Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Finset
open scoped Topology

theorem approx_fin {ι : Type} (f: ι → ℂ): ∃ S: Finset ι,
    |(∑' p, f p).re| ≤ 1/10 + ∑ p ∈ S, ‖f p‖ := by
  by_cases hs: Summable f
  · obtain ⟨S,hS⟩ := (Metric.tendsto_nhds.mp hs.hasSum (1/10) (by norm_num)).exists
    rw [dist_comm,dist_eq_norm] at hS
    refine ⟨S,(Zm _).trans ?_⟩
    have h:= Xt ((∑' p, f p) - (∑ p ∈ S, f p)) (∑ p ∈ S, f p)
    rw [ZT] at h
    exact h.trans (Q6 hS.le (XS _ _))
  · exact ⟨∅,by rw [tsum_eq_zero_of_not_summable hs]; norm_num⟩

theorem coeff (n: ℕ) (hn: 8 ≤ (n:ℝ)) (z: ℂ) (hy: 2 ≤ |z.im|) :
    ‖vcY n z‖ ≤ 3 / z.im^2 + Real.exp (Real.log n * z.re) / z.im^2:= by
  have b6: 0 < (n:ℝ):= by linarith
  have r8 : (n:ℂ) ≠ 0:= by exact_mod_cast (show n ≠ 0 by exact_mod_cast b6.ne')
  have hi: 0 < |z.im| := by linarith
  have sz:= hi.trans_le (Q2 z)
  have ha: |z.im| ≤ ‖2-z‖ := by simpa using Q2 (2-z)
  have hb: |z.im| ≤ ‖1+z‖ := by simpa using Q2 (1+z)
  have h0:= Qj.mp sz
  have h2:= Qj.mp (hi.trans_le ha)
  have h1:= Qj.mp (hi.trans_le hb)
  have y5: 0 < z.im^2:= by rw [← sq_abs]; positivity
  have a1 {a b: ℂ} (h: |z.im| ≤ ‖a‖) (h' : |z.im| ≤ ‖b‖) :
      z.im^2 ≤ ‖a*b‖ := by
    rw [norm_mul,← sq_abs,Xi]
    exact Qw h h' hi.le (norm_nonneg _)
  have hc: vcY n z = 2 / (z*(2-z)) - (3/(n:ℂ)) / ((2-z)*(1+z)) -
      (n:ℂ)^z / (z*(1+z)):= by
    rw [vcY,Complex.cpow_neg_one,add_comm z 1]
    field_simp
    ring
  have hnz: ‖(n:ℂ)^z‖ = Real.exp (Real.log n * z.re):= by
    rw [X0 r8,Complex.norm_exp,← Complex.ofReal_natCast,
      ← Complex.ofReal_log b6.le,Complex.re_ofReal_mul]
  rw [hc]
  apply Qc (ZB _ _)
  apply Q6
  · apply Qc (ZB _ _)
    rw [norm_div,norm_div,norm_div,Complex.norm_natCast]
    norm_num
    rw [← norm_mul,← norm_mul]
    have h3: 3 / (n:ℝ) ≤ 1:= by rw [div_le_iff₀ b6]; linarith
    apply Qc (Q6 (Q8 (by norm_num: (0:ℝ) ≤ 2) y5
      (a1 (Q2 _) ha)) (div_le_div₀ (by norm_num) h3 y5 (a1 ha hb)))
    exact QA (by ring)
  · rw [norm_div,hnz]
    exact Q8 (by positivity) y5 (a1 (Q2 _) hb)

theorem scale_exp {t y b: ℝ} (ht: 0 < t) (hy: 0 < |y|) :
    t * Real.exp (Real.log t*b) / y^2 =
      t^2 * Real.exp (-(1-b)*Real.log t-2*Real.log |y|):= by
  rw [Real.exp_sub,two_mul,Real.exp_add,Zt hy,← Xi,sq_abs,
    show -(1-b)*Real.log t = Real.log t*b - Real.log t by ring,
    Real.exp_sub,Zt ht]
  field_simp

end ZM

namespace ZM
open Chebyshev Real Finset MeasureTheory
open scoped ArithmeticFunction

theorem part (n: ℕ) (t: ℝ) (hl: n ≤ t) (hu: t ≤ (n:ℝ)+1) :
    (∫ u in (0:ℝ)..t, Chebyshev.psi u) = (∫ u in (0:ℝ)..(n:ℝ), Chebyshev.psi u) +
      (t - n)*Chebyshev.psi n:= by
  have h: (∫ u in (n:ℝ)..t, Chebyshev.psi u) =
           (∫ _ in (n:ℝ)..t, Chebyshev.psi n):= by
    apply intervalIntegral.integral_congr_Ioo_of_le hl
    intro u f2
    have he: ⌊u⌋₊ = n:= Wv (by linarith [f2.1] : 0 ≤ u) |>.mpr
      ⟨f2.1.le,f2.2.trans_le hu⟩
    rw [psi_eq_psi_coe_floor u,he]
  rw [QY,smul_eq_mul] at h
  rw [← h]
  exact (Z9 psi_mono.intervalIntegrable
    psi_mono.intervalIntegrable).symm

theorem integer_integral (n: ℕ) :
    (∫ u in (0:ℝ)..(n:ℝ), Chebyshev.psi u) =
    ∑ k ∈ range n, (Λ k: ℝ)*((n:ℝ)-k):= by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,part n _ (by linarith) le_rfl,ih,add_sub_cancel_left,one_mul]
    have he: Chebyshev.psi n = ∑ k ∈ range (n+1), (Λ k: ℝ):= by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast,show range (n+1) = Icc 0 n by ext; simp,
          ← add_sum_Ioc_eq_sum_Icc (Zk n)]
      simp
    rw [he,sum_range_succ,sum_range_succ,add_sub_cancel_left,mul_one,← add_assoc,← ZC]
    congr 1
    apply Zx rfl
    intros
    ring

theorem factor_integral (n: ℕ) (hn: 1 ≤ n) :
    (∫ u in (0:ℝ)..(n:ℝ), Chebyshev.psi u) =
    n * ∑ k ∈ range n, (Λ k: ℝ)*(1-(k:ℝ)/n):= by
  rw [integer_integral,QO]
  apply Zx rfl
  have hp: 0 < (n:ℝ):= by exact_mod_cast hn
  intros
  field_simp

theorem numeric {n u psi E d W M: ℝ}
    (hn: 8 ≤ n) (hu: 0 ≤ u) (f2 : u ≤ 1)
    (hp: 0 ≤ psi) (ic : psi ≤ 6*n)
    (he: 1 - 3/(2*n) ≤ E) (he' : E ≤ 1)
    (hd: -0.6 ≤ d) (uk : d ≤ 0)
    (hw: |n*W| ≤ n*(1/10+3/19)+M) :
    |n*W+n*E-7*n/2+3-(n-1)*d+u*psi-u*n-u^2/2| ≤ 4*(n+u)+M:= by
  have b6: 0 < n:= by linarith
  have he1: n-3/2 ≤ n*E:= by
    apply Qc _ (Qa he b6.le)
    exact QA (by field_simp)
  have ha:= Qa he' b6.le
  have hb:= Qa hd (by linarith: 0 ≤ n-1)
  have hc:= Qa uk (by linarith: 0 ≤ n-1)
  have hu1:= Qb f2 b6.le
  have hu2:= Qa ic hu
  have hu3:= Qm hu hp
  have hu4:= pow_le_pow_left₀ hu f2 2
  obtain ⟨hwl, hwr⟩ := Xe.mp hw
  apply Xe.mpr
  constructor <;> linarith only [hn,hu,he1,ha,hb,hc,hu1,hu2,hu3,hu4,hwl,hwr,Qx u]

end ZM

namespace ZM
open Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Finset Chebyshev
open scoped ArithmeticFunction

noncomputable def weight (t: ℝ) (z: ℂ): ℝ :=
  (analyticOrderNatAt riemannZeta z: ℝ) * Real.exp (-(1-z.re)*Real.log t - 2*Real.log |z.im|)

noncomputable def principal (n: ℕ) (p: vaF): ℂ :=
  (analyticOrderNatAt van p: ℂ) * vcY n p

theorem single_weight (n: ℕ) (t: ℝ) (hn: 8 ≤ (n:ℝ)) (ht: (n:ℝ) ≤ t) (p: vaF) :
    n * ‖principal n p‖ ≤ 3*n * (mult p / (p:ℂ).im^2) + t^2 * weight t p:= by
  have b6: 0 < (n:ℝ):= by linarith
  have i5:= b6.trans_le ht
  have hm:= vaJ p
  have hi: 0 < |(p:ℂ).im| := by linarith only [far p]
  have hr:= (Erdos985.Analytic.vbJ p.2).1
  have a6:= Qq.mpr (Qb
    (Qk b6 ht) hr.le)
  have h:= Qw ht a6 (QF _).le i5.le
  have hq:= Qa (Qp h
    (Qx (p:ℂ).im)) hm
  rw [scale_exp (b:= (p:ℂ).re) i5 hi] at hq
  unfold weight principal
  rw [norm_mul,Complex.norm_natCast,(match_zeta (far p)).2]
  apply Qc (Qa
    (Qa (coeff n hn p (far p)) hm) b6.le)
  change (n:ℝ) * (mult p * _) ≤ _ + t^2 * (mult p * _)
  linear_combination hq

theorem zeros (n: ℕ) (t: ℝ) (hn: 8 ≤ (n:ℝ)) (ht: (n:ℝ) ≤ t) :
    ∃ S: Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 2 ≤ |z.im|) ∧
    |(n:ℝ)*(∑' p, principal n p).re| ≤
      n*(1/10+3/19) + t^2 * ∑ z ∈ S, weight t z:= by
  obtain ⟨S,hS⟩ := approx_fin (principal n)
  let e: vaF ↪ ℂ := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨S.map e,?_,?_⟩
  · intro z hz
    obtain ⟨p,_,rfl⟩ := mem_map.mp hz
    exact ⟨(match_zeta (far p)).1.mpr p.2,far p⟩
  · rw [abs_mul,Q5 (Qi n),sum_map]
    apply Qc (Qa hS (Qi n))
    have h2:= quadratic.2
    have hq:= (h2.1.sum_le_tsum S (λ p _ ↦ QD (vaJ p) (Qx _))).trans h2.2
    have hw:= Qt (s:=S) (λ p _ ↦ single_weight n t hn ht p)
    rw [ZC,← QO,← QO,← QO] at hw
    change _ ≤ _ + t^2 * ∑ p ∈ S, weight t p
    linarith only [hw,Qa hq (Qi n)]

theorem explicit_majorant: SmoothedInterval.H1:= by
  intro t ht
  let n:= ⌊t⌋₊
  have ht8: (8:ℝ) ≤ t:= by
    exact ((by norm_num: (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) (by decide: 3 ≤ 626))).trans ht
  have r8 : 8 ≤ n:= Nat.le_floor (by norm_num;exact ht8)
  have hn: 8 ≤ (n:ℝ):= by exact_mod_cast r8
  have hx: 1 ≤ n:= by omega
  have b6: 0 < (n:ℝ):= by linarith
  have hl: (n:ℝ) ≤ t:= ZQ (by linarith only [ht8])
  have hu: t ≤ (n:ℝ)+1:= (Zl _).le
  obtain ⟨S,hS,hW⟩ := zeros n t hn hl
  refine ⟨S,hS,?_⟩
  have hE:= (veM n hx).2
  have hd:= vdX.2
  have ic : Chebyshev.psi n ≤ 6*(n:ℝ):= by
    apply Qc (psi_le_const_mul_self b6.le)
    apply Qb _ b6.le
    rw [show (4:ℝ)=2*2 by norm_num,Qu (by norm_num) (by norm_num)]
    linarith only [Zd]
  have h:= numeric hn (show 0 ≤ t-n by linarith) (by linarith)
    (psi_nonneg _) ic hE.1 hE.2 hd.1 hd.2 hW
  rw [add_sub_cancel] at h
  have f4:= congrArg Complex.re (vgr n hx)
  have e1: (1 - 1 / (n: ℂ)) = ((1 - 1 / n: ℝ): ℂ):= by push_cast; rfl
  have e2: ((n: ℂ) / 2 + (Real.log n: ℂ) - 7 / 2 + 3 / (n: ℂ))
      = (((n: ℝ) / 2 + Real.log n - 7 / 2 + 3 / n: ℝ): ℂ):= by push_cast; rfl
  rw [e1, e2] at f4
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at f4
  rw [part n t hl hu, factor_integral n hx, f4]
  apply Qc _ h
  apply QA
  congr 1
  unfold principal
  field_simp
  ring

end ZM
namespace Shifted
noncomputable section
def kernel (s β T: ℝ): ℝ :=
  (s - β) / ((s - β)^2 + T^2) + (s - 1 + β) / ((s - 1 + β)^2 + T^2)

def u (s β : ℝ):= s*(s-1)+β*(1-β)

theorem positive {s β : ℝ} (hs: 1 < s) (h0: 0 ≤ β) (h1: β ≤ 1) :
    0 < u s β := by
  unfold u
  exact add_pos_of_pos_of_nonneg (Xy (by linarith) (by linarith))
    (Qm h0 (by linarith))

theorem kernel_eq {s β : ℝ} (hs: 1 < s) (h0: 0 ≤ β) (h1: β ≤ 1) (T: ℝ) :
    kernel s β T =
      (2*s-1)*((u s β + T^2)/((u s β + T^2)^2 + (2*β-1)^2*T^2)):= by
  have h: 0 < s - β := by linarith
  have h' : 0 < s - 1 + β := by linarith
  have e: (u s β + T^2)^2 + (2*β-1)^2*T^2 =
      ((s-β)^2 + T^2)*((s-1+β)^2+T^2):= by unfold u; ring
  rw [e]
  unfold kernel
  field_simp
  unfold u
  ring

theorem order_ratio {x y c t: ℝ} (hx: 0 < x) (hy: x ≤ y)
    (nq: 1 ≤ y) (hc: 0 ≤ c) (uu : c ≤ 1) (ht: 0 ≤ t) :
    (y+t)/((y+t)^2 + c*t) ≤ (x+t)/((x+t)^2+c*t):= by
  have h: 0 < y:= hx.trans_le hy
  have hk: c*t ≤ (x+t)*(y+t):= by
    have hct: c*t ≤ t:= XP ht uu
    exact hct.trans ((show t ≤ x+t by linarith).trans
      (ZO (by positivity) (by linarith)))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Qm (QX.mpr hy) (QX.mpr hk)]

/-- A criterion for differencing the contributions of two reflected zeros.
The separation of the second abscissa has no upper bound here except via k. -/
theorem kernel_pair {s b k β : ℝ} (hs: 1 < s) (hb: s ≤ b)
    (ob: 1 ≤ b*(b-1)) (hk: k*(2*b-1) ≤ 2*s-1)
    (h0: 0 ≤ β) (h1: β ≤ 1) (T: ℝ) :
    k * kernel b β T ≤ kernel s β T:= by
  have bv := hs.trans_le hb
  rw [kernel_eq bv h0 h1, kernel_eq hs h0 h1, ← mul_assoc]
  have hu:= positive bv h0 h1
  have nr: u s β ≤ u b β := by
    unfold u
    linarith only [Qm (QX.mpr hb) (show 0 ≤ b+s-1 by linarith)]
  have f2 : 1 ≤ u b β :=
    ob.trans (Qr (Qm h0 (by linarith)))
  have hh: (2*β-1)^2 ≤ 1:= by nlinarith
  exact Qw hk (order_ratio (positive hs h0 h1) nr f2 (Qx _) hh (Qx T))
    (by positivity) (by linarith)

theorem isolate {s b k β : ℝ} (hs: 1 < s) (hb: s ≤ b)
    (hk: 0 ≤ k) (hj: k*(2*b-1)*s ≤ b*(b-1))
    (h0: 0 ≤ β) (h1: β ≤ 1) :
    1/(s-β) + k * kernel b β 0 ≤ kernel s β 0:= by
  have hp:= hs.trans_le hb
  have vd:= positive hp h0 h1
  have hx: 0 < s-β := by linarith
  have hy: 0 < s-1+β := by linarith
  have eq: kernel b β 0 = (2*b-1)/u b β := by
    rw [kernel_eq hp h0 h1]
    ring_nf
    field_simp
    <;> ring
  have eq' : kernel s β 0 = 1/(s-β) + 1/(s-1+β):= by
    unfold kernel
    simp only [zero_pow (by decide: 2 ≠ 0), add_zero]
    field_simp
  rw [eq, eq', add_le_add_iff_left, ← Q0, div_le_div_iff₀ vd hy, one_mul]
  exact (Qa (by linarith: s-1+β ≤ s)
    (Qm         hk (by linarith))).trans (hj.trans
      (Qr (Qm h0 (by linarith))))

theorem numerical {r β : ℝ} (hr: 0 < r) (hr' : r ≤ 13/120)
    (h0: 0 ≤ β) (h1: β ≤ 1) :
    let s:= 1+r
    let b:= 1.619+0.93*r
    (∀ T, 0.4465 * kernel b β T ≤ kernel s β T) ∧
    1/(s-β) + 0.4465 * kernel b β 0 ≤ kernel s β 0:= by
  intro s b
  have hs: 1 < s:= by unfold s; linarith
  have hb: s ≤ b:= by unfold s b; linarith
  have ob: 1 ≤ b*(b-1):= by unfold b; nlinarith
  have hj: 0.4465*(2*b-1)*s ≤ b*(b-1):= by unfold s b; nlinarith
  have hk: 0.4465*(2*b-1) ≤ 2*s-1:= by unfold s b; linarith
  exact ⟨kernel_pair hs hb ob hk h0 h1, isolate hs hb (by norm_num) hj h0 h1⟩

theorem poly (x: ℝ) :
    0 ≤ 11.01814792+18.798816*x+11.5352*(2*x^2-1)+
      4.72*(4*x^3-3*x)+(8*x^4-8*x^2+1):= by
  have h: 0 ≤ 8*((x+0.91)*(x+0.27))^2:= by positivity
  linarith only [h]

theorem finish {Q β : ℝ} (hQ: 30 ≤ Q) (hb: β < 1)
    (h: 18.798816/(1+3.25/Q-β) ≤ 11.01814792/(3.25/Q) + 9.977948928*(Q/9.67)) :
    1 ≤ (1-β)*Q:= by
  have hq: 0 < Q:= by linarith
  by_contra! he
  have hx: 0 < 1 + 3.25/Q - β := by
    linarith only [hb, show 0 < 3.25/Q by positivity]
  have h1: 1 + 3.25/Q - β < 4.25/Q:= by
    field_simp
    linarith
  have hl:= Qf (div_lt_div_of_pos_left (by norm_num) hx h1) h
  field_simp at hl
  <;> linarith
end
end Shifted

namespace Six
def D: Nat:= 10^14
def step (n: Nat): Nat:= n^2 / D
def liftPow (a: Nat): Nat → Nat
  | 0 => a
  | i+1 => step (liftPow a i)

def lower (p q: Nat): Nat:= liftPow (D+D*p/(q*65536)) 16
def scale (a w s: Nat): Nat:= (D*w*a*s)/(a^2*D+s)
def cost (s: Nat): Nat :=
  scale 2500 300 s + scale 10000 400 s + scale 40000 200 s +
  scale 200000 110 s + scale 2000000 20 s + scale 50000000 4 s
def q (i: Nat): Nat:= max 300000 (967*(i+1-232))
def row (i: Nat): Bool :=
  decide (430^2 * 10000 * D^2 ≤ cost (lower (2*i) 100) * lower 4300000 (q i))
def block (i: Nat): Nat → Bool
 | 0 => true
 | n+1 => row (i+n) && block i n

set_option maxRecDepth 6000 in
theorem checked: block 540 1860 = true:= by decide +kernel

theorem using_block (i k j: Nat) (h: block i k = true) (l: i ≤ j) (r: j < i+k) :
    row j = true:= by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [block, Bool.and_eq_true] at h
    by_cases he: j = i+k
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem certified (i: Nat) (hl: 540 ≤ i) (hu: i < 2400) :
     430^2 * 10000 * D^2 ≤ cost (lower (2*i) 100) * lower 4300000 (q i) :=
  Wj (using_block 540 1860 i checked hl hu)

end Six

namespace Six
open Real

theorem Dpos: (0:ℝ) < D:= by norm_num [D]

theorem iter_est {a: ℕ} {z: ℝ} (ha: (a:ℝ) ≤ D * exp z) (k: ℕ) :
    (liftPow a k: ℝ) ≤ D * exp (2^k*z):= by
  have hd:= Dpos
  induction k with
  | zero => simpa [liftPow] using ha
  | succ k ih =>
    rw [liftPow,step]
    apply Qc Xw
    rw [XO, div_le_iff₀ hd]
    apply Qc (pow_le_pow_left₀ (Qi _) ih 2)
    rw [show (2:ℝ)^(k+1)*z = 2^k*z+2^k*z by ring, exp_add]
    exact QA (by ring)

theorem lower_exp (p b: ℕ) (hb: 0 < b) :
    (lower p b: ℝ) ≤ D * exp (p/(b:ℝ)):= by
  have hd:= Dpos
  have bv : (0:ℝ) < b:= by exact_mod_cast hb
  let z:= (p:ℝ)/(b*65536)
  have base: ((D+D*p/(b*65536):ℕ):ℝ) ≤ D * exp z:= by
    rw [Nat.cast_add]
    apply Qc (Ws (Xw (m:=D*p) (n:=b*65536)) (D:ℝ))
    apply Qc _ (Qa (QN z) hd.le)
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    unfold z
    exact QA (by ring)
  unfold lower
  have h:= iter_est base 16
  rw [show (2:ℝ)^16*z = p/(b:ℝ) by unfold z; field_simp; ring] at h
  exact h

noncomputable def value (a w: ℕ) (y: ℝ): ℝ := w * (a:ℝ) * y / ((a:ℝ)^2 + y)
noncomputable def total (y: ℝ): ℝ :=
  value 2500 300 y + value 10000 400 y + value 40000 200 y +
  value 200000 110 y + value 2000000 20 y + value 50000000 4 y

theorem scale_est {y: ℝ} {s: ℕ} (hs: (s:ℝ) ≤ D*y) (hy: 0 < y)
    (a w: ℕ) (ha: 0 < a): (scale a w s: ℝ) ≤ D*value a w y:= by
  have hd:= Dpos
  have bw : (0:ℝ) < a:= by exact_mod_cast ha
  unfold scale value
  apply Qc Xw
  simp only [Nat.cast_add,Nat.cast_mul,XO]
  rw [← Q0,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Qa hs
    (show 0 ≤ (D:ℝ)*w*(a:ℝ)^3 by positivity)]

theorem cost_est {y: ℝ} {s: ℕ} (hs: (s:ℝ) ≤ D*y) (hy: 0 < y) :
    (cost s: ℝ) ≤ D*total y:= by
  unfold cost total
  simp only [Nat.cast_add, mul_add]
  exact Q6 (Q6 (Q6 (Q6 (Q6
    (scale_est hs hy 2500 300 (by decide)) (scale_est hs hy 10000 400 (by decide)))
    (scale_est hs hy 40000 200 (by decide))) (scale_est hs hy 200000 110 (by decide)))
    (scale_est hs hy 2000000 20 (by decide))) (scale_est hs hy 50000000 4 (by decide))

noncomputable def Q (u: ℝ): ℝ := max 30 (9.67*(u-2.32))

theorem q_est {i: ℕ} {u: ℝ} (hi: 540 ≤ i) (hx: 100*u < (i:ℝ)+1) :
    10000*Q u ≤ (q i:ℝ):= by
  have hn: 232 ≤ i+1:= by omega
  have h₁ : (300000:ℝ) ≤ (q i:ℝ):= by
    exact_mod_cast (show 300000 ≤ q i from Qh _ _)
  have h₂ : ((967*(i+1-232):ℕ):ℝ) ≤ (q i:ℝ):= by
    exact_mod_cast (show 967*(i+1-232) ≤ q i from Qo _ _)
  rw [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_add] at h₂
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h₂
  unfold Q
  rcases Zo (9.67*(u-2.32)) 30 with h|h
  · rw [Zy h]; linarith only [h₁]
  · rw [ZL h]; linarith only [h₂,hx]

set_option maxRecDepth 6000 in
theorem majorant {u: ℝ} (hu: 5.4 ≤ u) (f2 : u < 24) :
    430^2 * exp (-(430/Q u)) ≤ total (exp (2*u))/10000:= by
  let i:= ⌊100*u⌋₊
  have hi: 540 ≤ i:= Nat.le_floor (by norm_num; linarith)
  have hj: i < 2400:= (Nat.floor_lt (by linarith: 0 ≤ 100*u)).mpr (by norm_num; linarith)
  have hl: (i:ℝ) ≤ 100*u:= ZQ (by linarith)
  have hr: 100*u < (i:ℝ)+1:= Zl _
  have hq: 0 < Q u:= Qf (by norm_num: (0:ℝ)<30) (Qh _ _)
  have hd:= Dpos
  have hqi: 0 < q i:= Qf (by decide: 0 < 300000) (Qh _ _)
  have hs: (lower (2*i) 100: ℝ) ≤ D * exp (2*u):= by
    apply Qc (lower_exp (2*i) 100 (by decide))
    apply Qa _ hd.le
    apply Qq.mpr
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hl]
  have he: (lower 4300000 (q i): ℝ) ≤ D * exp (430/Q u):= by
    apply Qc (lower_exp _ _ hqi)
    apply Qa _ hd.le
    apply Qq.mpr
    rw [div_le_div_iff₀ (show (0:ℝ)<q i by exact_mod_cast hqi) hq]
    norm_num only [Nat.cast_ofNat]
    linarith only [q_est hi hr]
  have cert: (430:ℝ)^2 * 10000 * (D:ℝ)^2 ≤
      (cost (lower (2*i) 100):ℝ) * (lower 4300000 (q i):ℝ):= by
    exact_mod_cast certified i hi hj
  have hc:= cost_est hs (QF _)
  have h:= cert.trans (Qw hc he (Qi _)
    ((Qi _).trans hc))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (QF _) (by norm_num)]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
  linarith only [h]

end Six

namespace Six
open Real
theorem attenuate {a L d: ℝ} (ha: 0 < a) (hl: a ≤ L) (hc: 2 ≤ d*a) :
    L^2 * exp (-(d*L)) ≤ a^2 * exp (-(d*a)):= by
  have hs: L ≤ a*exp ((d*(L-a))/2):= by
    apply Qc _ (Qa (QN _) ha.le)
    linarith only [Qb hc (QX.mpr hl)]
  have h:= Qb (pow_le_pow_left₀ (ha.le.trans hl) hs 2)
    (QF (-(d*L))).le
  rw [mul_pow, sq (exp _), mul_assoc, ← exp_add, ← exp_add,
    show d*(L-a)/2 + d*(L-a)/2 + -(d*L) = -(d*a) by ring] at h
  exact h

theorem exp_lb (n: ℕ): (2.718:ℝ)^n ≤ exp n:= by
  have h:= pow_le_pow_left₀ (by norm_num: (0:ℝ) ≤ 2.718)
    (show (2.718:ℝ) ≤ exp 1 by linarith [Wa]) n
  rw [← exp_nat_mul,mul_one] at h
  exact h

theorem small {L d: ℝ} (hl: 430 ≤ L) (hd: 1/30 ≤ d) :
    L^2 * exp (-(d*L)) ≤ 0.13:= by
  apply (attenuate (by norm_num) hl (by linarith)).trans
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (QF _)]
  have h: (2.718:ℝ)^14 * (4/3) ≤ exp (d*430):= by
    have he: (4/3:ℝ) ≤ exp (1/3):= by linarith [QN (1/3)]
    apply Qc (Qw (exp_lb 14) he (by norm_num) (by positivity))
    rw [← exp_add,Qq]
    norm_num
    linarith
  apply Qc _ (Qa h (by norm_num: (0:ℝ)≤0.13))
  norm_num

theorem large {L d u: ℝ} (hl: 430 ≤ L) (hu: 24 ≤ u)
    (hd: 1 ≤ d*Q u): L^2 * exp (-(d*L)-2*u) ≤ 0.001*exp (-(5/4)*u):= by
  have i2: 0 < u:= by linarith
  have hq: 0 < Q u:= Qf (by norm_num: (0:ℝ)<30) (Qh _ _)
  have hd0: 0 < d:= by
    by_contra! h
    linarith only [hd,mul_nonpos_of_nonpos_of_nonneg h hq.le]
  have hq' : Q u ≤ 10*u:= max_le (by linarith) (by linarith)
  have h1: L ≤ (10*u)*exp (d*L/2):= by
    have h: d*L ≤ exp (d*L/2):= by
      rw [show d*L/2 = (d*L/2-1)+1 by ring, exp_add]
      apply Qc _ (Qw (show d*L/2 ≤ exp (d*L/2-1) by
        linarith only [QN (d*L/2-1)]) (show 2 ≤ exp 1 by
        linarith [Wa]) (by norm_num) (by positivity))
      linarith
    apply Qc _ (Qa h (show 0 ≤ 10*u by positivity))
    linarith only [Qb
      (hd.trans (Qa hq' hd0.le)) (show 0 ≤ L by linarith)]
  have h2: (10*u)^2*exp (-(3/4*u)) ≤ 0.001:= by
    have he:= attenuate (by norm_num) hu (d:=3/4) (by norm_num)
    have hm: (24:ℝ)^2*exp (-(3/4*24)) ≤ 0.00001:= by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (QF _)]
      rw [show (3/4*24:ℝ) = (18:ℕ) by norm_num]
      apply Qc _ (Qa (exp_lb 18) (by norm_num))
      norm_num
    linarith only [he,hm]
  have h3:= pow_le_pow_left₀ (show 0 ≤ L by linarith) h1 2
  apply Qc (Qb h3 (QF _).le)
  apply Qc _ (Qb h2 (QF _).le)
  rw [mul_pow,sq (exp _),mul_assoc,← exp_add,← exp_add,
    show d*L/2+d*L/2+(-(d*L)-2*u)= -(3/4*u)+(-(5/4)*u) by ring,exp_add,mul_assoc]

theorem medium {L d u: ℝ} (hl: 430 ≤ L) (hu: 5.4 ≤ u) (f2 : u < 24)
    (hd: 1 ≤ d*Q u) :
    L^2*exp (-(d*L)) ≤ total (exp (2*u))/10000:= by
  have hq: 0 < Q u:= Qf (by norm_num: (0:ℝ)<30) (Qh _ _)
  have hq' : Q u ≤ 215:= max_le (by norm_num) (by linarith)
  have uk : 1/Q u ≤ d:= (div_le_iff₀ hq).mpr hd
  have hs: 2 ≤ (1/Q u)*430:= by
    rw [Wf, le_div_iff₀ hq]; linarith
  apply Qc _ (majorant hu f2)
  apply Qc (Qa
    (Qq.mpr (neg_le_neg (Qb uk (by linarith: 0 ≤ L))))
    (Qx L))
  simpa only [Wf,one_mul] using attenuate (by norm_num) hl hs

end Six

namespace Six
open Real Finset ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld

noncomputable def reflect: vaF ↪ vaF:= {
  toFun:= λ p ↦ ⟨1-p.val, (vip p.val).trans p.property⟩
  inj' := by
    intro p q h
    have hh: 1-p.val = 1-q.val:= congrArg (λ x: vaF ↦ x.val) h
    exact Subtype.ext (by linear_combination -hh)
}

theorem mult_reflect (p: vaF): mult (reflect p) = mult p:= by
  let g: ℂ → ℂ := λ z ↦ 1-z
  have h: van ∘ g = van:= funext vip
  have hg: AnalyticAt ℂ g p.val:= analyticAt_const.sub analyticAt_id
  have hg' : deriv g p.val ≠ 0:= by
    have ha: HasDerivAt g (-1) p.val:= (hasDerivAt_id' p.val).const_sub 1
    rw [ha.deriv]; norm_num
  have he: analyticOrderAt (van ∘ g) p.val = analyticOrderAt van (g p.val) :=
    analyticOrderAt_comp_of_deriv_ne_zero hg hg'
  rw [h] at he
  change (analyticOrderNatAt van (g p.val):ℝ) = analyticOrderNatAt van p.val
  unfold analyticOrderNatAt
  rw [he]

noncomputable def k (a: ℝ) (p: vaF):= mult p * (a/(a^2 + p.val.im^2))

theorem k_reflect (a: ℝ) (p: vaF): k a (reflect p) = k a p:= by
  unfold k
  rw [mult_reflect]
  change mult p * (a/(a^2+(1-p.val).im^2)) = _
  simp [Complex.sub_im]

theorem whole (S: Finset vaF) {a b: ℝ} (ha: 2500 ≤ a) (hb: a ≤ exp b) :
    ∑ p ∈ S, k a p ≤ 21/20*((b-17/10)/2 + 0.026):= by
  have hh: 1 ≤ a+1/2:= by linarith
  have hf:= paired _ hh
  have hs:= hf.summable.sum_le_tsum S (λ p _ ↦ pair_nn hh p)
  rw [hf.tsum_eq] at hs
  have dd : ∑ p ∈ S, pair (a+1/2) p ≤ (b-17/10)/2 + 0.026:= by
    apply hs.trans
    have b2:= Z2 (show 0 < a by linarith) |>.mpr hb
    have a3: 12/5/a ≤ 0.001:= (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith only [vig (show 2 ≤ a by linarith),vfx,ZM.log_pi2,b2,a3]
  apply Qc _ (Qa dd (by norm_num: (0:ℝ) ≤ 21/20))
  rw [QO]
  apply Qt
  intro p _
  unfold k pair
  rw [mul_left_comm (21/20:ℝ)]
  exact Qa
    (point_hi (by linarith) (Erdos985.Analytic.vbJ p.property) p.val.im) (vaJ p)

theorem half (S: Finset vaF) (hr: ∀ p ∈ S, 1/2 < p.val.re)
    {a b: ℝ} (ha: 2500 ≤ a) (hb: a ≤ exp b) :
    ∑ p ∈ S, k a p ≤ 21/40*((b-17/10)/2 + 0.026):= by
  classical
  have hd: Disjoint S (S.map reflect):= by
    rw [disjoint_left]
    intro p hp hi
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hi
    have h: 1/2 < (1-q.val).re:= hr (reflect q) hp
    rw [Complex.sub_re,Complex.one_re] at h
    linarith only [h,hr q hq]
  have hw:= whole (S ∪ S.map reflect) ha hb
  rw [sum_union hd,sum_map] at hw
  simp only [k_reflect] at hw
  linarith only [hw]

theorem sample_log {a b: ℝ} (n: ℕ) (hn: 0 ≤ b-n+1) (ha: a ≤ (2.718:ℝ)^n*(b-n+1)) :
    a ≤ exp b:= by
  apply ha.trans
  apply Qc (Qw (exp_lb n) (QN _) hn (by positivity))
  rw [← exp_add]
  exact Qq.mpr (by linarith)

noncomputable def sampledCost (p: vaF): ℝ :=
  (300*k 2500 p + 400*k 10000 p + 200*k 40000 p + 110*k 200000 p +
    20*k 2000000 p + 4*k 50000000 p)/10000

theorem all_six (S: Finset vaF) (h: ∀ p ∈ S, 1/2 < p.val.re) :
    ∑ p ∈ S, sampledCost p ≤ 0.222:= by
  have h1:= half S h (a:=2500) (b:=8) le_rfl (sample_log 8 (by norm_num) (by norm_num))
  have h2:= half S h (a:=10000) (b:=9.5) (by norm_num) (sample_log 9 (by norm_num) (by norm_num))
  have h3:= half S h (a:=40000) (b:=11) (by norm_num) (sample_log 11 (by norm_num) (by norm_num))
  have h4:= half S h (a:=200000) (b:=12.5) (by norm_num) (sample_log 12 (by norm_num) (by norm_num))
  have h5:= half S h (a:=2000000) (b:=15) (by norm_num) (sample_log 15 (by norm_num) (by norm_num))
  have h6:= half S h (a:=50000000) (b:=18) (by norm_num) (sample_log 18 (by norm_num) (by norm_num))
  unfold sampledCost
  rw [← sum_div]
  simp only [ZC,← QO]
  linarith only [h1,h2,h3,h4,h5,h6]

theorem sample_value (p: vaF) :
    sampledCost p = mult p * (total (p.val.im^2)/10000 / p.val.im^2):= by
  have h:= ordinate p
  have hy: p.val.im ≠ 0:= by intro he; rw [he] at h; norm_num at h
  have hs (a w: ℕ): mult p * value a w (p.val.im^2) / p.val.im^2 =
      w * k a p:= by
    unfold k value
    rw [← Q0,div_right_comm]
    field_simp
  unfold sampledCost total
  rw [← Q0,← Q0,div_right_comm _ 10000]
  simp only [mul_add,add_div,hs,Nat.cast_ofNat]
end Six

namespace Six
open Real

theorem log3hi: log 3 ≤ 1.1:= by
  have h: (1.025:ℝ)^4 ≤ exp 0.1:= by
    have hh:= pow_le_pow_left₀ (by norm_num: (0:ℝ)≤1.025)
      (show (1.025:ℝ) ≤ exp 0.025 by linarith [QN 0.025]) 4
    rw [← Xp] at hh
    norm_num at hh ⊢
    exact hh
  apply (Z2 (by norm_num: (0:ℝ)<3)).mpr
  rw [show (1.1:ℝ)=1+0.1 by norm_num,exp_add]
  apply Qc _ (Qw (show (2.718:ℝ) ≤ exp 1 by linarith [Wa]) h
    (by norm_num) (by positivity))
  norm_num

theorem shifted_log {T: ℝ} (ht: 4 ≤ T) :
    log T-2.39+8/T ≤ Q (log T)/9.67:= by
  apply (le_div_iff₀ (by norm_num: (0:ℝ)<9.67)).mpr
  have i5: 0 < T:= by linarith
  have h2: log 2 ≤ 0.7:= by linarith [Zd]
  have hq: 30 ≤ Q (log T):= Qh _ _
  rcases Zo T 16 with h|h
  · have hb:= Qk i5 (show T ≤ (2:ℝ)^4 by norm_num; exact h)
    rw [Qn] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have he: 8/T ≤ 2:= (div_le_iff₀ i5).mpr (by linarith)
    linarith only [hb,hq,h2,he]
  rcases Zo T 128 with h'|h'
  · have hb:= Qk i5 (show T ≤ (2:ℝ)^7 by norm_num; exact h')
    rw [Qn] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have he: 8/T ≤ 0.5:= (div_le_iff₀ i5).mpr (by linarith)
    linarith only [hb,hq,h2,he]
  · have hh: 9.67 * (log T - 2.32) ≤ Q (log T):= Qo _ _
    have he: 8/T ≤ 1/16:= (div_le_iff₀ i5).mpr (by linarith)
    linarith only [he,hh]

noncomputable def cap (Y: ℝ):= (1-0.4465)/2*(log Y-1.83)+3/Y

/-- The four positive-frequency estimates can be supplied separately.
The pole at the first frequency is the only retained zero. -/
theorem region_of_estimates {T β a b c d e: ℝ} (ht: 4 ≤ T) (hb: β < 1)
    (ha: a ≤ 1/(3.25/Q (log T))-0.88)
    (h1: b ≤ cap T-1/(1+3.25/Q (log T)-β))
    (h2: c ≤ cap (2*T)) (h3: d ≤ cap (3*T)) (h4: e ≤ cap (4*T))
    (h0: 0 ≤ 11.01814792*a+18.798816*b+11.5352*c+4.72*d+e) :
    1 ≤ (1-β)*Q (log T):= by
  have hq: 30 ≤ Q (log T):= Qh _ _
  have i5: 0 < T:= by linarith
  have hl2: log 2 ≤ 0.7:= by linarith [Zd]
  have hl4: log 4 ≤ 1.4:= by
    rw [show (4:ℝ)=2*2 by norm_num, Qu (by norm_num) (by norm_num)]
    linarith only [hl2]
  unfold cap at h1 h2 h3 h4
  rw [Qu (by norm_num) i5.ne',← div_div] at h2 h3 h4
  apply Shifted.finish hq hb
  have hp: 0 < 1/T:= by positivity
  have he:= shifted_log ht
  simp only [div_eq_mul_inv, one_mul] at h1 h2 h3 h4 ha hp he ⊢
  linarith only [ha,h0,h1,h2,h3,h4,hl2,log3hi,hl4,hp,he]

end Six

namespace Six
open Real Finset ZM Erdos985.Analytic Schoenfeld
open SmoothedInterval

def Region: Prop :=
  ∀ z: ℂ, riemannZeta z = 0 → 2 ≤ |z.im| → 1 ≤ (1-z.re)*Q (log |z.im|)

noncomputable def massTerm (L: ℝ) (p: vaF) :=
  mult p * exp (-(1-p.val.re)*L - 2*log |p.val.im|)

theorem each {L: ℝ} (hl: 430 ≤ L) (p: vaF)
    (hr: 1 ≤ (1-p.val.re)*Q (log |p.val.im|)) :
    L^2 * massTerm L p ≤ 0.13*(mult p / p.val.im^2) +
      0.001 * (mult p * exp (-(5/4)*log |p.val.im|)) +
      (if 1/2 < p.val.re then sampledCost p else 0):= by
  let u:= log |p.val.im|
  let d:= 1-p.val.re
  have hm:= vaJ p
  have hy: 0 < |p.val.im| := by linarith only [far p]
  have hk: 0 ≤ sampledCost p:= by unfold sampledCost k; positivity
  have hi: 0 ≤ (if 1/2 < p.val.re then sampledCost p else 0):= by split <;> positivity
  have eq: L^2 * massTerm L p = (L^2 * exp (-(d*L))) * (mult p / p.val.im^2):= by
    unfold massTerm d
    rw [exp_sub,two_mul,exp_add,exp_log hy,← Xi,sq_abs,Wk]
    ring
  by_cases hb: 1/30 ≤ d
  · rw [eq]
    apply Qc (Qb (small hl hb) (by positivity))
    exact Qc (Qr (by positivity)) (Qr hi)
  have hβ : 1/2 < p.val.re:= by unfold d at hb; linarith
  have hu: 5.4 ≤ u:= by
    by_contra! f2
    have hq: Q u = 30:= Zy (by linarith)
    change 1 ≤ d * Q u at hr
    rw [hq] at hr
    linarith
  by_cases ht: u < 24
  · rw [eq,if_pos hβ]
    apply Qc _ (QR (by positivity))
    rw [sample_value]
    have h:= medium hl hu ht hr
    unfold u at h
    rw [two_mul,exp_add,exp_log hy,← Xi,sq_abs] at h
    apply Qc (Qb h (by positivity))
    exact QA (by ring)
  · have h:= large hl (ZN ht) hr
    apply Qc _ (Qr hi)
    apply Qc _ (QR (by positivity))
    unfold massTerm
    rw [Wk (1-p.val.re)]
    linarith only [Qa h hm]

theorem aggregate (region: Region) {L: ℝ} (hl: 430 ≤ L) (S: Finset vaF) :
    L^2 * ∑ p ∈ S, massTerm L p ≤ 0.239:= by
  have hh:= quadratic.2
  have hq:= (hh.1.sum_le_tsum S (λ p _ ↦ QD (vaJ p) (Qx _))).trans hh.2
  have hi:= moment_bound S
  have hs:= all_six (S.filter (λ p ↦ 1/2 < p.val.re))
    (λ _ h ↦ (QC.mp h).2)
  rw [sum_filter] at hs
  have ht (p: vaF): 1 ≤ (1-p.val.re)*Q (log |p.val.im|) :=
    region p ((match_zeta (far p)).1.mpr p.property) (far p)
  have hf:= Qt (s:=S) (λ p _ ↦ each hl p (ht p))
  simp only [ZC, ← QO] at hf
  linarith only [hf,hq,hi,hs]

theorem result (region: Region) (t: ℝ) (hx: (2:ℝ)^626 ≤ t) :
    |(∫ u in (0:ℝ)..t, Chebyshev.psi u) - t^2/2| ≤
      6/25*(t/log t)^2:= by
  have ht: 0 < t:= Qf (by positivity) hx
  have hl: 430 ≤ log t:= by
    have h:= Qk (by positivity) hx
    rw [Qn] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Z8]
  obtain ⟨S,hS,he⟩ := explicit_majorant t hx
  let e: ↥S ↪ vaF:= {
    toFun:= λ p ↦ ⟨p.val,(match_zeta (hS p p.property).2).1.mp (hS p p.property).1⟩
    inj' := by
      intro p q h
      exact Subtype.ext (congrArg (λ t: vaF ↦ (t:ℂ)) h)
  }
  have h:= aggregate region hl (S.attach.map e)
  rw [sum_map] at h
  rw [show (6/25:ℝ)=0.239+1/1000 by norm_num]
  apply absorb_linear ht (by linarith) he
  apply Qc _ h
  apply Qa _ (Qx _)
  rw [← sum_attach]
  exact QA (Zx rfl λ p _ ↦ by
    rw [(match_zeta (hS p p.property).2).2]
    rfl)

theorem short_prime (region: Region): SquareTail:= by
  intro x hx _
  have g0: 1 ≤ x:= Qc (one_le_pow₀ (by norm_num)) hx
  have h:= prime_of_mean (d:= 1) g0 (start_log hx) le_rfl (by norm_num)
    (λ   t ht ↦  by
      rw [one_mul]
      linarith only [(Xe.mp (result region t (hx.trans ht))).1])
    (λ   t ht ↦  by
      rw [one_mul]
      linarith only [(Xe.mp (result region t (hx.trans ht))).2])
  simpa only [mul_one] using h

end Six
namespace Six
open Real
open ArithmeticFunction hiding log
noncomputable def neglog (σ t: ℝ) :=
  let z: ℂ := ⟨σ,t⟩
  (-deriv riemannZeta z / riemannZeta z).re

noncomputable def amp (σ : ℝ) (n: ℕ):= (Λ n:ℝ) * exp (-(log n * σ))

theorem series (σ t: ℝ) (hs: 1 < σ) :
    HasSum (λ n ↦ amp σ n * cos (t*log n)) (neglog σ t):= by
  let s: ℂ := ⟨σ,t⟩
  have dd : 1 < s.re:= hs
  have c4: HasSum (LSeries.term (λ n ↦ (Λ n:ℂ)) s)
      (-deriv riemannZeta s / riemannZeta s):= by
    rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div dd]
    exact (LSeriesSummable_vonMangoldt dd).hasSum
  have h:= Complex.reCLM.hasSum c4
  refine h.congr_fun ?_
  intro n
  symm
  change (LSeries.term (λ n ↦ (Λ n:ℂ)) s n).re = _
  rcases X4 n 0 with rfl|hn
  · simp [amp]
  · rw [ZJ                      hn,X0                          (by exact_mod_cast hn: (n:ℂ) ≠ 0)]
    rw [show Complex.log (n:ℂ) = (log (n:ℝ):ℂ) by
          simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Qi n)).symm,
        div_eq_mul_inv,← Complex.exp_neg]
    simp only [amp,Complex.re_ofReal_mul,Complex.exp_re,Complex.neg_re,Complex.neg_im,
      Complex.im_ofReal_mul,cos_neg,s]
    ring_nf

noncomputable def diff (σ b T: ℝ):= neglog σ T - 0.4465*neglog b T

theorem nonnegative {σ b: ℝ} (hs: 1 < σ) (hb: σ ≤ b) (T: ℝ) :
    0 ≤ 11.01814792*diff σ b 0 + 18.798816*diff σ b T +
      11.5352*diff σ b (2*T) + 4.72*diff σ b (3*T) + diff σ b (4*T):= by
  have h (u: ℝ): HasSum (λ n ↦ (amp σ n - 0.4465*amp b n)*cos (u*log n))
      (diff σ b u):= by
    have he:= (series σ u hs).sub ((series b u (hs.trans_le hb)).mul_left 0.4465)
    exact he.congr_fun (by intro n; ring)
  have he:= (((((h 0).mul_left 11.01814792).add ((h T).mul_left 18.798816)).add
    ((h (2*T)).mul_left 11.5352)).add ((h (3*T)).mul_left 4.72)).add (h (4*T))
  rw [← he.tsum_eq]
  apply Zb
  intro n
  have hn: 0 ≤ log (n:ℝ):= by
    rcases X4 n 0 with rfl|hn
    · simp
    exact Qs (by exact_mod_cast XM.mpr hn)
  have hm: 0 ≤ (Λ n:ℝ):= vonMangoldt_nonneg
  have ha: 0 ≤ amp σ n - 0.4465*amp b n:= by
    apply QX.mpr
    apply Qc (XP (show 0 ≤ amp b n by unfold amp; positivity) (by norm_num))
    apply Qa _ hm
    exact Qq.mpr (neg_le_neg (Qa hb hn))
  have h4: cos (4*T*log n) = 8*cos (T*log n)^4-8*cos (T*log n)^2+1:= by
    rw [show 4*T*log n = 2*(2*(T*log n)) by ring,cos_two_mul,cos_two_mul]
    ring
  simp only [zero_mul,cos_zero,mul_one,h4,show 2*T*log n = 2*(T*log n) by ring,
    show 3*T*log n = 3*(T*log n) by ring,cos_two_mul,cos_three_mul]
  linarith only [Qm ha (Shifted.poly (cos (T*log n)))]
end Six

namespace Six
open Complex ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Filter Topology
open scoped ComplexConjugate

theorem zetaDeriv (n: ℕ): conj ∘ iteratedDeriv n riemannZeta ∘ conj =
    iteratedDeriv n riemannZeta:= by
  induction n with
  | zero =>
    ext z; simp [riemannZeta_conj]
  | succ n ih =>
    rw [iteratedDeriv_succ,← deriv_conj_conj, ih]

def zstar (p: vaF): vaF:= ⟨conj p.val, by
  have hh: 2 ≤ |(conj p.val).im| := by simpa using far p
  apply (match_zeta hh).1.mp
  rw [riemannZeta_conj,(match_zeta (far p)).1.mpr p.property,map_zero]⟩

theorem zstar_mult (p: vaF): mult (zstar p) = mult p:= by
  have ha (z: vaF): AnalyticAt ℂ riemannZeta z.val:= by
    have hz: z.val ≠ 1:= by
      intro h
      have he:= far z
      rw [h] at he
      norm_num at he
    exact analyticOn_riemannZeta z.val hz
  have ht: analyticOrderAt riemannZeta p.val ≠ ⊤ := by
    intro h
    have he:= (match_zeta (far p)).2
    unfold analyticOrderNatAt at he
    rw [h] at he
    exact veB p.property he.symm
  have hn:= Nat.cast_analyticOrderNatAt ht
  have hm:= (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha p)).mp hn.symm
  have hz (k: ℕ): iteratedDeriv k riemannZeta (zstar p).val = 0 ↔
      iteratedDeriv k riemannZeta p.val = 0:= by
    have h:= congrFun (zetaDeriv k) p.val
    change conj (iteratedDeriv k riemannZeta (zstar p).val) = _ at h
    rw [← h,map_eq_zero]
  have ho:= (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha (zstar p))
    (n:= analyticOrderNatAt riemannZeta p.val)).mpr
    ⟨λ k hk ↦ (hz k).mpr (hm.1 k hk),λ h ↦ hm.2 ((hz _).mp h)⟩
  unfold mult
  rw [← (match_zeta (far p)).2,← (match_zeta (far (zstar p))).2]
  exact congrArg (λ t: ℕ ↦ (t:ℝ)) (by
    unfold analyticOrderNatAt at *
    rw [ho,ENat.toNat_natCast])

noncomputable def revZ (p: vaF):= reflect (zstar p)

theorem revZ_re (p: vaF): (revZ p).val.re = 1-p.val.re:= by
  change (1-conj p.val).re = _
  simp

theorem revZ_im (p: vaF): (revZ p).val.im = p.val.im:= by
  change (1-conj p.val).im = _
  simp

theorem revZ_mult (p: vaF): mult (revZ p) = mult p:= by
  rw [revZ,mult_reflect,zstar_mult]

noncomputable def mirror: vaF ≃ vaF :=
  Function.Involutive.toPerm revZ (by
    intro p
    apply Subtype.ext
    apply Complex.ext
    · rw [revZ_re,revZ_re]; ring
    · rw [revZ_im,revZ_im])

noncomputable def hc (s t: ℝ) :=
  (deriv van (⟨s,t⟩:ℂ) / van (⟨s,t⟩:ℂ)).re

noncomputable def shiftrow (s t: ℝ) (p: vaF) :=
  mult p * ((s-p.val.re)/((s-p.val.re)^2+(t-p.val.im)^2)
          + p.val.re/(p.val.re^2+p.val.im^2))

theorem row_sum (s t: ℝ) (hs: 1 ≤ s) :
    HasSum (shiftrow s t) (hc s t + (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2):= by
  have a2: van 0 ≠ 0:= by rw [vcj]; norm_num
  have rq: van (⟨s,t⟩:ℂ) ≠ 0:= by
    intro h
    have h' := (Erdos985.Analytic.vbJ h).2
    change s < 1 at h'
    exact h'.not_ge hs
  obtain ⟨-, b, H⟩ := vcM vbs a2 vek
  obtain ⟨-, e0⟩ := H 0 a2
  obtain ⟨ss, es⟩ := H (⟨s,t⟩:ℂ) rq
  have hz: ∀ ρ : vaF, (analyticOrderNatAt van ρ : ℂ) * (1 / (0 - (ρ : ℂ)) + 1 / ρ) = 0:= by
    intro ρ; simp
  simp only [hz, tsum_zero, add_zero, vfn, vcj, div_one] at e0
  have hb: b.re = -((2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2):= by
    have du: completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1:= by
      rw [← completedRiemannZeta₀_one_sub]; norm_num
    have:= vbX
    rw [← e0, du, neg_re]
    rw [show (2 * completedRiemannZeta₀ 1).re = 2 * (completedRiemannZeta₀ 1).re by
      simp [mul_re]] at this
    linarith
  have f4:= Complex.reCLM.hasSum ss.hasSum
  simp only [Complex.reCLM_apply] at f4
  unfold hc
  rw [es,add_re,hb,neg_add_eq_sub, ZT]
  refine f4.congr_fun λ p ↦ ?_
  simp only [shiftrow, mult, mul_re,natCast_re,natCast_im,zero_mul,sub_zero,add_re,one_div,
    inv_re,normSq_apply,sub_re,sub_im]
  ring

noncomputable def kr (s t: ℝ) (p: vaF) :=
    mult p * Shifted.kernel s p.val.re (t-p.val.im)

theorem kernel_sum {s: ℝ} (hs: 1 ≤ s) (t: ℝ): HasSum (kr s t) (2*hc s t):= by
  have h:= row_sum s t hs
  have h' := (mirror.hasSum_iff (f:= shiftrow s t)).mpr h
  have he:= (h.add h').sub mass
  rw [show hc s t + (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2 +
      (hc s t + (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2) -
       (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi)) = 2*hc s t by ring] at he
  refine he.congr_fun λ p ↦ ?_
  change kr s t p = shiftrow s t p + shiftrow s t (revZ p) - pair 1 p
  unfold kr shiftrow pair Shifted.kernel
  rw [revZ_mult,revZ_im,revZ_re,show s-(1-p.val.re)=s-1+p.val.re by ring]
  ring

theorem ksub {r: ℝ} (hr: 0 < r) (hu: r ≤ 13/120) (t: ℝ) :
    let s:= 1+r
    let b:= 1.619+0.93*r
    0 ≤ hc s t - 0.4465*hc b t ∧
    ∀ p: vaF, p.val.im = t → 1/2 < p.val.re →
      1/(s-p.val.re) ≤ hc s t - 0.4465*hc b t:= by
  classical
  intro s b
  have hs: 1 ≤ s:= by unfold s; linarith
  have hb: 1 ≤ b:= by unfold b; linarith
  have h:= (kernel_sum hs t).sub ((kernel_sum hb t).mul_left 0.4465)
  let f (p: vaF):= kr s t p - 0.4465 * kr b t p
  have hn (p: vaF): 0 ≤ f p:= by
    obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.property
    have hp:= (Shifted.numerical hr hu h0.le h1.le).1 (t-p.val.im)
    unfold f kr s b
    linarith only [Qa hp (vaJ p)]
  constructor
  · have hh: 0 ≤ ∑' i, f i:= Zb hn
    change HasSum f _ at h
    rw [h.tsum_eq] at hh
    linarith
  intro p hi hp
  have d5: p ≠ revZ p:= by
    intro hh
    have hq:= congrArg (λ q: vaF ↦ q.val.re) hh
    change p.val.re = (revZ p).val.re at hq
    rw [revZ_re] at hq
    linarith
  have he: f (revZ p) = f p:= by
    unfold f kr Shifted.kernel
    rw [revZ_mult,revZ_im,revZ_re,show s-(1-p.val.re)=s-1+p.val.re by ring,
      show b-(1-p.val.re)=b-1+p.val.re by ring,
      show s-1+(1-p.val.re)=s-p.val.re by ring,show b-1+(1-p.val.re)=b-p.val.re by ring]
    ring
  change HasSum f _ at h
  have f2 := h.summable.sum_le_tsum {p,revZ p} (λ i _ ↦ hn i)
  rw [Finset.sum_pair d5,he,h.tsum_eq] at f2
  have hf: 1/(s-p.val.re) ≤ f p:= by
    obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.property
    have a0: 0 < s-p.val.re:= by linarith
    have dj := (Shifted.numerical hr hu h0.le h1.le).2
    have hsc:= Qb (one_le_mult p)
      (show 0 ≤ 1/(s-p.val.re) by positivity)
    unfold f kr
    rw [hi,sub_self]
    unfold s b at *
    linarith only [hsc,Qa dj (vaJ p)]
  linarith only [f2,hf]
end Six

namespace Six
open Real Filter Topology Finset Erdos985.Analytic.BoundsAux
noncomputable def pot (x y: ℝ):= (log (x^2+y^2))/2
noncomputable def rat (x y: ℝ):= x/(x^2+y^2)

theorem one_cell {x y: ℝ} (hx: 1 ≤ x) (hy: 0 < |y|) :
    let e:= pot (x+1) y - pot x y - rat x y
    let b:= 1/(x+|y|-1) - 1/(x+|y|)
    (-3*b ≤ e ∧ e ≤ b):= by
  have a2: 0 < x:= by linarith
  have hp: 0 < x+|y|-1:= by linarith
  have hq: 0 < x+|y| := by linarith
  have hd: 0 < x^2+y^2:= by positivity
  have he: 0 < (x+1)^2+y^2:= by positivity
  have hu: 0 < ((x+1)^2+y^2)/(x^2+y^2):= by positivity
  have hb: 1/(2*(x^2+y^2)) ≤ 1/(x+|y|-1) - 1/(x+|y|):= by
    field_simp
    linarith only [Qx (x-|y|),sq_abs y,hq]
  have i3: -3*(1/(2*(x^2+y^2))) ≤
      (1-(((x+1)^2+y^2)/(x^2+y^2))⁻¹)/2 - rat x y:= by
    unfold rat
    rw [inv_div]
    field_simp
    linarith only [hx,Qx y]
  have m8:= Q9 hu
  have fb:= ZA hu
  rw [Zs he.ne' hd.ne'] at m8 fb
  have i8: (((x+1)^2+y^2)/(x^2+y^2)-1)/2 - rat x y = 1/(2*(x^2+y^2)):= by
    unfold rat
    field_simp
    ring
  dsimp only [pot]
  constructor <;> linarith only [hb,i3,i8,m8,fb]

theorem many_cells {x y: ℝ} (hx: 1 ≤ x) (hy: 0 < |y|) (n: ℕ) :
    let e:= pot (x+n) y - pot x y - ∑ k ∈ range n, rat (x+k) y
    (-3/|y| ≤ e ∧ e ≤ 1/|y|):= by
  have step (k: ℕ):= one_cell (show 1 ≤ x + k by exact hx.trans (Qr
    (Qi k))) hy
  let a (k: ℕ):= 1/(x+k+|y|-1)
  let f (k: ℕ):= pot (x+k) y
  have ha (k: ℕ): a (k+1) = 1/(x+k+|y|):= by
    unfold a
    push_cast
    ring
  have hf (k: ℕ): f (k+1) = pot (x+k+1) y:= by
    unfold f
    push_cast
    rw [add_assoc]
  have h0: a 0 - a n ≤ 1/|y| := by
    have h: a 0 ≤ 1/|y| := by
      unfold a
      apply Qy hy
      norm_num
      linarith
    have h' : 0 ≤ a n:= one_div_nonneg.mpr (by linarith [Qi (α:=ℝ) n])
    linarith
  have i3: -3*∑ k ∈ range n, (a k-a (k+1)) ≤
      (∑ k ∈ range n, (f (k+1)-f k)) - ∑ k ∈ range n, rat (x+k) y:= by
    rw [QO,← Zz]
    apply Qt
    intro k _
    rw [ha,hf]
    exact (step k).1
  have m8: (∑ k ∈ range n, (f (k+1)-f k)) - ∑ k ∈ range n, rat (x+k) y ≤
      ∑ k ∈ range n, (a k-a (k+1)):= by
    rw [← Zz]
    apply Qt
    intro k _
    rw [ha,hf]
    exact (step k).2
  rw [sum_range_sub,Xh] at i3 m8
  simp only [f,Nat.cast_zero,add_zero] at i3 m8
  dsimp
  simp only [div_eq_mul_inv, one_mul] at h0 ⊢
  constructor <;> linarith only [h0,i3,m8]
end Six

namespace Six
open Real Filter Topology Finset Erdos985.Analytic.BoundsAux
theorem limit_pot (x y: ℝ) (hx: 1 ≤ x) :
    Tendsto (λ n: ℕ ↦ pot (x+n) y - log n) atTop (𝓝 0):= by
  have h1:= (tendsto_const_div_atTop_nhds_zero_nat x).add_const 1
  have h2:= tendsto_const_div_atTop_nhds_zero_nat y
  have h3:= (h1.pow 2).add (h2.pow 2)
  norm_num at h3
  have h:= (h3.log (by norm_num)).div_const 2
  rw [Real.log_one,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have r8 : 0 < (n:ℝ):= by positivity
  change log ((x/n+1)^2+(y/n)^2)/2 = _
  rw [show (x/n+1)^2+(y/n)^2 = ((x+n)^2+y^2)/(n:ℝ)^2 by field_simp]
  unfold pot
  have a2: 0 < x:= by linarith
  rw [Zs (by positivity) (by positivity),Qn]
  push_cast
  ring

theorem expansion {w: ℂ} (hw: 1 ≤ w.re) :
    Tendsto (λ n: ℕ ↦ log n - ∑ k ∈ range n, rat (w.re+k) w.im)
      atTop (𝓝 (Complex.digamma w).re):= by
  have hh:= Complex.reCLM.hasSum (vgs (w:=w) (by linarith))
  rw [Complex.digamma_one] at hh
  simp only [Complex.reCLM_apply,Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at hh
  have he: HasSum (λ k: ℕ ↦ 1 / ((k:ℝ)+1) - rat (w.re+k) w.im)
      ((Complex.digamma w).re - -Real.eulerMascheroniConstant):= by
    refine hh.congr_fun λ k ↦ ?_
    rw [show (k:ℂ)+1 = (((k:ℝ)+1:ℝ):ℂ) by push_cast; rfl,
      ← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
    simp only [rat,one_div,Complex.ofReal_one,Complex.inv_re,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,zero_add]
    ring
  have ha: ∀ n, ∑ k ∈ range n, 1/((k:ℝ)+1) = (harmonic n:ℝ):= by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,harmonic_succ];push_cast;ring
  have ht:= he.tendsto_sum_nat.sub XZ
  simp only [Zz,ha] at ht
  rw [show (Complex.digamma w).re - -Real.eulerMascheroniConstant -
      Real.eulerMascheroniConstant = (Complex.digamma w).re by ring] at ht
  exact ht.congr (λ n ↦ by ring)

theorem digamma_bounds {w: ℂ} (hw: 1 ≤ w.re) (hy: 0 < |w.im|) :
    -3/|w.im| ≤ (Complex.digamma w).re - pot w.re w.im ∧
    (Complex.digamma w).re - pot w.re w.im ≤ 1/|w.im| := by
  have h:= ((limit_pot w.re w.im hw).add (expansion hw)).sub_const (pot w.re w.im)
  rw [zero_add] at h
  constructor
  · apply ge_of_tendsto h
    exact Qe λ n ↦ by linarith only [(many_cells hw hy n).1]
  · apply le_of_tendsto h
    exact Qe λ n ↦ by linarith only [(many_cells hw hy n).2]
end Six

namespace Six
open ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Real Finset
noncomputable def dg (s t: ℝ) :=
  (Complex.digamma (⟨s/2+1,t/2⟩:ℂ)).re

theorem decomp {s: ℝ} (hs: 1 < s) (t: ℝ) :
    neglog s t = (s-1)/((s-1)^2+t^2) + dg s t/2 - log π/2 - hc s t:= by
  let z: ℂ := ⟨s,t⟩
  have hz: 1 < z.re:= hs
  have hw: ∀ m: ℕ, z/2 ≠ -(m:ℂ):= by
    intro m h
    have he:= congrArg Complex.re h
    simp at he
    linarith [Qi (α:=ℝ) m]
  have i8: (⟨s/2+1,t/2⟩:ℂ) = z/2+1:= by
    apply Complex.ext <;> simp [z]
  have h: -deriv riemannZeta z / riemannZeta z =
      1/(z-1) + Complex.digamma (z/2+1)/2 - (log π:ℂ)/2 - deriv van z / van z:= by
    rw [neg_div,vcv hz,vfk,Xv _ hw,inv_div]
    ring
  unfold dg neglog hc
  rw [i8]
  have hh:= congrArg Complex.re h
  simp only [Complex.sub_re,Complex.add_re,one_div,Complex.inv_re,
    Complex.normSq_apply,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
    Complex.div_ofNat_re,Complex.ofReal_re] at hh
  change (-deriv riemannZeta z / riemannZeta z).re = _
  rw [hh]
  simp only [z,Xi]

theorem axis_cost {s: ℝ} (hs: 1 < s) :
    0 ≤ hc s 0 ∧ hc s 0 ≤ s/19:= by
  have h:= kernel_sum hs.le 0
  have hq:= quadratic.2
  have i3 (p: vaF): 0 ≤ kr s 0 p:= by
    obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.property
    have hp:= vaJ p
    have ha: 0 < s - p.val.re:= by linarith
    have hb: 0 < s - 1 + p.val.re:= by linarith
    unfold kr Shifted.kernel
    positivity
  have m8  (p: vaF): kr s 0 p ≤ 2*s*(mult p/p.val.im^2):= by
    obtain ⟨h0,h1⟩ := Erdos985.Analytic.vbJ p.property
    have hh:= ordinate p
    have ha: 0 < s - p.val.re:= by linarith
    have hb: 0 < s - 1 + p.val.re:= by linarith
    have hi {a: ℝ} (ha: 0 < a) (hb: a ≤ s) :
        a/(a^2+(0-p.val.im)^2) ≤ s/p.val.im^2:= by
      rw [zero_sub,neg_sq]
      exact div_le_div₀ (by linarith) hb (by linarith) (QR (Qx _))
    unfold kr Shifted.kernel
    apply Qc (Qa
      (Q6 (hi ha (by linarith)) (hi hb (by linarith))) (vaJ p))
    exact QA (by ring)
  have hl: 0 ≤ ∑' p, kr s 0 p:= Zb i3
  have hu:= h.summable.tsum_le_tsum m8 (hq.1.mul_left (2*s))
  rw [h.tsum_eq] at hl hu
  rw [QK] at hu
  constructor <;> linarith only [hl,hu,Qa hq.2 (by linarith: 0 ≤ s)]
end Six

namespace Six
open Real Erdos985.Analytic.BoundsAux Erdos985.Analytic.PrincipalAux Finset

noncomputable def rise (x: ℝ):= ∑ k ∈ range 15, 1/(x+k)

theorem rise_anti {a b: ℝ} (ha: 0 < a) (hb: a ≤ b): rise b ≤ rise a:= by
  apply Qt
  intro k _
  exact Qy (by positivity) (by linarith)

theorem real_dg {s: ℝ} (hs: 1 < s) :
    let x:= s/2+1
    log (x+14) - rise x ≤ dg s 0 ∧ dg s 0 ≤ log (x+15) - rise x:= by
  intro x
  have hx: 0 < x:= by unfold x;linarith
  have hn: ∀ m: ℕ, (x:ℂ) ≠ -(m:ℂ):= by
    intro m he
    have h:= congrArg Complex.re he
    simp at h
    linarith [Qi (α:=ℝ) m]
  have hd: dg s 0 + rise x = rD (x+15):= by
    have h:= Complex.digamma_apply_add_nat hn 15
    have he: (x:ℂ) + (↑(15:ℕ):ℂ) = ((x+15:ℝ):ℂ):= by push_cast;rfl
    rw [he,veS (by positivity)] at h
    have ha: (⟨s/2+1,(0:ℝ)/2⟩:ℂ) = (x:ℂ):= by apply Complex.ext <;> simp [x]
    have hh (k: ℕ): ((x:ℂ)+k)⁻¹ = ((1/(x+k):ℝ):ℂ):= by push_cast;rw [one_div]
    simp only [hh,← Complex.ofReal_sum] at h
    unfold dg rise
    rw [ha]
    simpa only [Complex.add_re,Complex.ofReal_re] using (congrArg Complex.re h.symm)
  have he:= veX (show 1 < x+15 by linarith)
  rw [show x+15-1 = x+14 by ring] at he
  constructor <;> linarith only [hd,he.1,he.2]

theorem log16: 2.772 ≤ log 16 ∧ log 16 ≤ 2.773:= by
  rw [show (16:ℝ) = 2^4 by norm_num,Qn]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith only [Zd,log_two_gt_d9]

theorem axis_upper {s: ℝ} (hs: 1 < s) (hu: s ≤ 1.11): dg s 0 ≤ 0.12:= by
  have hb:= rise_anti (show 0 < s/2+1 by linarith) (show s/2+1 ≤ 1.555 by linarith)
  have hh:= vgk (show 0 < s/2+1+15 by linarith) (show (0:ℝ)<16 by norm_num)
  have he: 2.773 + 0.555/16 - rise 1.555 ≤ 0.12:= by norm_num [rise,sum_range_succ]
  linarith only [(real_dg hs).2, hb, hh, log16.2, he,hu]

theorem axis_lower {b: ℝ} (hb: 1.619 ≤ b): 0.25 ≤ dg b 0:= by
  have h:= rise_anti (show (0:ℝ) < 1.8 by norm_num) (show 1.8 ≤ b/2+1 by linarith)
  have hl:= Qk (show (0:ℝ)<15.8 by norm_num)
    (show 15.8 ≤ b/2+1+14 by linarith)
  have hh:= vgk (show (0:ℝ) < 16 by norm_num) (show (0:ℝ)<15.8 by norm_num)
  have he: 0.25 ≤ 2.772 - (16/15.8-1) - rise 1.8:= by norm_num [rise,sum_range_succ]
  linarith only [(real_dg (show 1 < b by linarith)).1,h,hl,hh,log16.1,he]

theorem zero_bound {r: ℝ} (hr: 0 < r) (hu: r ≤ 13/120) :
    diff (1+r) (1.619+0.93*r) 0 ≤ 1/r-0.88:= by
  let s:= 1+r
  let b:= 1.619+0.93*r
  have hs: 1 < s:= by unfold s;linarith
  have hb: 1 < b:= by unfold b;linarith
  have hbs: b ≤ 1.72:= by unfold b;linarith
  have h (x: ℝ) (hx: 1 < x) :
      neglog x 0 = 1/(x-1) + dg x 0/2 - log π/2 - hc x 0:= by
    rw [decomp hx,show (x-1)/((x-1)^2+(0:ℝ)^2) = 1/(x-1) by
      have hp: 0 < x-1:= by linarith
      rw [sq (0:ℝ),zero_mul,add_zero];field_simp]
  have hn:= Qy (show 0 < b-1 by linarith)
    (show b-1 ≤ 0.72 by linarith)
  change neglog s 0 - 0.4465*neglog b 0 ≤ _
  rw [h s hs,h b hb,show s-1=r by unfold s;ring]
  linarith only [hn,hbs,(axis_cost hs).1,(axis_cost hb).2,vhQ,
    axis_lower (show 1.619 ≤ b by unfold b;linarith),
    axis_upper hs (by unfold s;linarith)]
end Six

namespace Six
open ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Real
theorem pot_cost {s t: ℝ} (hs: 1 < s) (ht: 0 < t) :
    log t - log 2 ≤ pot (s/2+1) (t/2) ∧
    pot (s/2+1) (t/2) ≤ log t - log 2 + (s+2)^2/(2*t^2):= by
  have ha: 0 < (t/2)^2:= by positivity
  have hb: 0 < (s/2+1)^2+(t/2)^2:= by positivity
  have he: log ((t/2)^2) = 2*(log t - log 2):= by
    rw [Qn,Zs ht.ne' (by norm_num)]
    norm_num
  have h:= BoundsAux.vgk hb ha
  have hq: ((s/2+1)^2+(t/2)^2)/(t/2)^2-1 = 2*((s+2)^2/(2*t^2)):= by
    field_simp
    ring
  unfold pot
  constructor
  · linarith only [he,Qk ha (QR (Qx (s/2+1)))]
  · linarith only [he,h,hq]

theorem positive_cost {s t: ℝ} (hs: 1 < s) (ht: 0 < t) :
    let l:= log t-log 2
    let a:= neglog s t + hc s t + log π/2
    l/2-3/t ≤ a ∧
      a ≤ l/2+1/t+((s-1)+(s+2)^2/4)/t^2:= by
  have hh:= digamma_bounds (w:=⟨s/2+1,t/2⟩) (by change 1 ≤ s/2+1;linarith)
    (by change 0 < |t/2|;rw [Zj (by positivity)];positivity)
  change -3/|t/2| ≤ dg s t - pot (s/2+1) (t/2) ∧
    dg s t - pot (s/2+1) (t/2) ≤ 1/|t/2| at hh
  rw [Zj (by positivity: 0<t/2)] at hh
  have hp: 0 < s-1:= by linarith
  have i3: 0 ≤ (s-1)/((s-1)^2+t^2):= by positivity
  have m8: (s-1)/((s-1)^2+t^2) ≤ (s-1)/t^2 :=
    div_le_div₀ hp.le le_rfl (by positivity) (QR (Qx _))
  have dh:= pot_cost hs ht
  rw [decomp hs]
  dsimp only
  have h1:= hh.1
  have h2:= hh.2
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul] at h1 h2 dh i3 m8 ⊢
  constructor <;> linarith only [h1,h2,dh.1,dh.2,i3,m8]

theorem high_cost {r t: ℝ} (hr: 0 < r) (hu: r ≤ 13/120) (ht: 4 ≤ t) :
    let s:= 1+r
    let b:= 1.619+0.93*r
    diff s b t + (hc s t - 0.4465*hc b t) ≤ cap t:= by
  intro s b
  have hs: 1 < s:= by unfold s; linarith
  have hb: 1 < b:= by unfold b; linarith
  have i5: 0 < t:= by linarith
  have ha: s ≤ 1.11:= by unfold s;linarith
  have he: ((s-1)+(s+2)^2/4)/t^2 ≤ 0.65/t:= by
    field_simp
    linarith only [ha,ht,pow_le_pow_left₀ (show 0 ≤ s+2 by linarith)
      (show s+2 ≤ 3.11 by linarith) 2]
  have h1:= (positive_cost hs i5).2
  have h2:= (positive_cost hb i5).1
  have hp: 0 < 1/t:= by positivity
  unfold cap diff
  simp only [div_eq_mul_inv, one_mul] at h1 h2 he hp ⊢
  linarith only [h1,h2,he,hp,log_two_gt_d9,vhQ]
end Six

namespace Six
open ZM Erdos985.Analytic Erdos985.Analytic.PrincipalAux Schoenfeld Real
theorem strip: Region:= by
  intro z hz hy
  let p: vaF:= ⟨z, (match_zeta hy).1.mp hz⟩
  let T:= |z.im|
  have ht: 4 ≤ T:= by
    have he: 19 < z.im^2:= ordinate p
    unfold T
    nlinarith [sq_abs z.im, Z7 z.im]
  have hq: 30 ≤ Q (log T):= Qh _ _
  have hqp: 0 < Q (log T):= by linarith
  have hβ : z.re < 1:= (Erdos985.Analytic.vbJ p.property).2
  change 1 ≤ (1-z.re) * Q (log T)
  by_cases hl: 1/2 < z.re
  swap
  · nlinarith
  obtain ⟨a,hi,he⟩ : ∃ a: vaF, a.val.im = T ∧ a.val.re = z.re:= by
    rcases Zo 0 z.im with h|h
    · exact ⟨p,(Q5 h).symm,rfl⟩
    · exact ⟨zstar p,(abs_of_nonpos h).symm,rfl⟩
  let r:= 3.25 / Q (log T)
  let s:= 1+r
  let b:= 1.619+0.93*r
  have hr: 0 < r:= by unfold r; positivity
  have hu: r ≤ 13/120:= (div_le_iff₀ hqp).mpr (by linarith)
  have hb: s ≤ b:= by unfold s b;linarith
  have hs: 1 < s:= by unfold s;linarith
  have hk (u: ℝ) (sg : 4 ≤ u): diff s b u ≤ cap u:= by
    have hm: diff s b u + (hc s u - 0.4465*hc b u) ≤ cap u:= high_cost hr hu sg
    exact Qc (Qr (ksub hr hu u).1) hm
  have hm: diff s b T ≤ cap T-1/(s-z.re):= by
    have dj := (ksub hr hu T).2 a hi (by rw [he]; exact hl)
    rw [he] at dj
    exact le_sub_iff_add_le.mpr
      (Qc (Q6 le_rfl dj) (high_cost hr hu ht))
  exact region_of_estimates ht hβ (zero_bound hr hu) hm (hk (2*T) (by linarith))
    (hk (3*T) (by linarith)) (hk (4*T) (by linarith)) (nonnegative hs hb T)

theorem prime_interval: SquareTail:= short_prime strip

end Six

namespace SquareWindow

private def powModAux (q a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % q
  | fuel + 1, n =>
    let b := powModAux q a fuel (n / 2)
    if n % 2 = 0 then b ^ 2 % q else (b ^ 2 * a) % q

private theorem powModAux_spec (q a fuel n : ℕ) (hn : n < 2 ^ fuel) :
    powModAux q a fuel n = a ^ n % q := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [powModAux, this]
  | succ fuel ih =>
    have aj : n / 2 < 2 ^ fuel :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [pow_succ] using hn)
    rw [powModAux, ih _ aj]
    split
    · rename_i h
      have he : n = (n / 2) * 2 := by omega
      rw [← Nat.pow_mod, ← pow_mul, ← he]
    · rename_i h
      have he : n = (n / 2) * 2 + 1 := by omega
      calc
        _ = ((a ^ (n / 2) % q) ^ 2 % q * (a % q)) % q := Nat.mul_mod _ _ _
        _ = ((a ^ (n / 2)) ^ 2 % q * (a % q)) % q := by rw [← Nat.pow_mod]
        _ = ((a ^ (n / 2)) ^ 2 * a) % q := (Nat.mul_mod _ _ _).symm
        _ = _ := by rw [← pow_mul, ← pow_succ, ← he]

private def powMod (q a n : ℕ) : ℕ := powModAux q a (n.log2 + 1) n

private theorem powMod_spec (q a n : ℕ) : powMod q a n = a ^ n % q := by
  apply powModAux_spec
  by_cases hn : n = 0
  · subst n
    decide
  · exact (Nat.log2_lt hn).mp (Wu _)

private theorem prime_of_proth {k s a : ℕ} (hk : 0 < k) (d8 : k < 2 ^ (s + 1))
    (ta : a ^ (k * 2 ^ s) % (k * 2 ^ (s + 1) + 1) = k * 2 ^ (s + 1) + 1 - 1) :
    (k * 2 ^ (s + 1) + 1).Prime := by
  let n := k * 2 ^ (s + 1) + 1
  change n.Prime
  change _ % n = n - 1 at ta
  have hn : 1 < n := by
    have : 0 < k * 2 ^ (s + 1) := by positivity
    dsimp [n]
    omega
  by_contra pe
  let r := n.minFac
  have de : r.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have eg : r ∣ n := Nat.minFac_dvd n
  have hr : 2 < r := by
    have := de.two_le
    by_contra! h
    have he : r = 2 := by omega
    rw [he] at eg
    have b87 : n = (k * 2 ^ s) * 2 + 1 := by
      dsimp [n]
      rw [pow_succ, Nat.mul_assoc]
    omega
  let : Fact r.Prime := ⟨de⟩
  let : Fact (2 < r) := ⟨hr⟩
  let u := (a : ZMod r) ^ k
  have b5 : ((a ^ (k * 2 ^ s) : ℕ) : ZMod r) = ((n - 1 : ℕ) : ZMod r) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← ta, Nat.mod_mod_of_dvd _ eg])
  have tb : ((n - 1 : ℕ) : ZMod r) = -1 := by
    apply Z6
    rw [← (Nat.cast_one : ((1 : ℕ) : ZMod r) = 1), ← Nat.cast_add,
      Wh (by omega : 1 ≤ n)]
    exact (ZMod.natCast_eq_zero_iff n r).mpr eg
  have aj : u ^ (2 ^ s) = -1 := by
    simpa only [u, ← pow_mul, XO] using b5.trans tb
  have aq : u ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ 2 s, pow_mul, aj]
    simp
  have d5 : u ^ (2 ^ s) ≠ 1 := aj.symm ▸ ZMod.neg_one_ne_one
  have hu : u ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity : (2 : ℕ) ^ (s + 1) ≠ 0)] at aq
    exact zero_ne_one aq
  obtain ⟨i, hi, j5⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one aq)
  have his : i = s + 1 := by
    by_contra h
    apply d5
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [j5]
    exact Nat.pow_dvd_pow _ (by omega)
  have uc := ZMod.orderOf_dvd_card_sub_one hu
  rw [j5, his] at uc
  have a4 : 2 ^ (s + 1) ≤ r - 1 := Nat.le_of_dvd (by omega) uc
  have a31 : 2 ^ (s + 1) + 1 ≤ r := by omega
  have y5 := Nat.minFac_sq_le_self (by omega : 0 < n) pe
  have c0 : n < (2 ^ (s + 1) + 1) ^ 2 := by
    have a0 : 0 < (2 : ℕ) ^ (s + 1) := by positivity
    have a1 := Nat.mul_lt_mul_of_pos_right d8 a0
    dsimp only [n]
    nlinarith
  exact (XF ((Nat.pow_le_pow_left a31 2).trans y5)) c0

private structure Cert where
  p : ℕ
  k : ℕ
  s : ℕ
  a : ℕ

private def fits (c : Cert) : Bool :=
  let q := c.k * 2^(c.s+1) + 1
  decide (0 < c.k ∧ c.k < 2^(c.s+1) ∧ powMod q c.a (c.k * 2^c.s) = q-1 ∧
    10^(c.p+1) < c.p*q ∧ 10*(c.p-1)*(c.p*q) ≤ (10*(c.p-1)+23)*10^(c.p+1))

private def certs : List Cert := [
  ⟨5,413,8,3⟩,
  ⟨7,3493,11,3⟩,
  ⟨11,86797,19,3⟩,
  ⟨13,114643,25,3⟩,
  ⟨17,107025,38,7⟩,
  ⟨19,74809,45,3⟩,
  ⟨23,75441,58,11⟩,
  ⟨29,114159,77,5⟩,
  ⟨31,83481,84,5⟩,
  ⟨37,66935,104,3⟩,
  ⟨41,73513,117,3⟩,
  ⟨43,109473,123,11⟩,
  ⟨47,122615,136,3⟩,
  ⟨53,103391,156,3⟩,
  ⟨59,88545,176,7⟩,
  ⟨61,66901,183,3⟩,
  ⟨67,116159,202,3⟩,
  ⟨71,67689,216,7⟩,
  ⟨73,101625,222,7⟩,
  ⟨79,89751,242,7⟩,
  ⟨83,104181,255,5⟩,
  ⟨89,92641,275,3⟩,
  ⟨97,126979,301,3⟩,
  ⟨101,74493,315,7⟩,
  ⟨103,113719,321,3⟩,
  ⟨107,67615,335,3⟩,
  ⟨109,102463,341,3⟩,
  ⟨113,121137,354,5⟩,
  ⟨127,76297,401,3⟩,
  ⟨131,90329,414,3⟩,
  ⟨137,82371,434,7⟩,
  ⟨139,126815,440,3⟩,
  ⟨149,68885,474,3⟩,
  ⟨151,107403,480,5⟩,
  ⟨157,97491,500,5⟩,
  ⟨163,89601,520,5⟩,
  ⟨167,106797,533,7⟩,
  ⟨173,98083,553,3⟩,
  ⟨179,90805,573,3⟩,
  ⟨181,35163,581,5⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem verified : certs.all fits = true := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem coverage : ((List.range 191).all λ p ↦
    !decide (5 ≤ p ∧ p.Prime) || certs.any λ c ↦ decide (c.p = p)) = true := by rfl

theorem initial {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h : p < 191) :
    ∃ q : ℕ, q.Prime ∧ 10^(p+1) < p*q ∧
      10*(p-1)*(p*q) ≤ (10*(p-1)+23)*10^(p+1) := by
  have ht := Wx.mp coverage p (List.mem_range.mpr h)
  have hc : (certs.any λ c ↦ decide (c.p=p)) = true := by simpa [hp,h5] using ht
  obtain ⟨c,s5,he⟩ := List.any_eq_true.mp hc
  have hv := Wx.mp verified c s5
  have eqp : c.p = p := Wj he
  subst p
  simp only [fits, decide_eq_true_eq, powMod_spec] at hv
  obtain ⟨hk,hb,hm,lo,hi⟩ := hv
  exact ⟨_, prime_of_proth hk hb hm, lo, hi⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem lower (p : ℕ) (hp : 191 ≤ p) :
    2^626*p ≤ 10^(p+1) ∧ 3^p*p ≤ 10^(p+1) := by
  induction p, hp using Nat.le_induction with
  | base => decide +kernel
  | succ p hp ih =>
    rw [pow_succ 10 (p+1),pow_succ 3 p]
    constructor
    · exact (Wc (2^626) (show p+1 ≤ p*10 by omega)).trans
        (by rw [← mul_assoc]; exact XW 10 ih.1)
    · calc
        _ = 3^p*(3*(p+1)) := by ring
        _ ≤ 3^p*(p*10) := Wc _ (by omega)
        _ ≤ _ := by rw [← mul_assoc]; exact XW 10 ih.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem finish (window : ∀ x : ℝ, (2:ℝ)^626 ≤ x → 1 < Real.log x →
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+2/Real.log x)) :
    OMA.R_oeis_a182750_R2.H1 := by
  intro p hp h5
  by_cases h : p < 191
  · exact initial hp h5 h
  let x : ℝ := 10^(p+1)/(p:ℝ)
  have a0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hx : 0 < x := by dsimp [x]; positivity
  have hL := lower p (ZN h)
  have ht : (2:ℝ)^626 ≤ x := (le_div_iff₀ a0).mpr (by exact_mod_cast hL.1)
  have hb : (3:ℝ)^p ≤ x := (le_div_iff₀ a0).mpr (by exact_mod_cast hL.2)
  have h3 : (1:ℝ) < Real.log 3 := (XJ (by norm_num)).mpr Real.exp_one_lt_three
  have hl := Qk (by positivity) hb
  rw [Qn] at hl
  have sr : (p:ℝ) < Real.log x := by
    exact Qf (by simpa only [mul_one] using Q1 h3 a0) hl
  have hp5 : (5:ℝ) ≤ p := by exact_mod_cast h5
  obtain ⟨q,hq,i3,m8⟩ := window x ht (by linarith only [sr,hp5])
  have hc : 10^(p+1) = (p:ℝ)*x := by dsimp only [x]; field_simp
  have he : (10:ℝ)^(p+1) < (p:ℝ)*q := by rw [hc]; exact Q1 i3 a0
  refine ⟨q,hq,by exact_mod_cast he,?_⟩
  let d : ℕ := 10*(p-1)
  have hd : (d:ℝ) = 10*((p:ℝ)-1) := by
    dsimp only [d]; rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
  have hw : (d:ℝ)*(1+2/Real.log x) ≤ d+23 := by
    rw [mul_add,mul_one,← Q0]
    apply Q6 le_rfl
    rw [div_le_iff₀ (a0.trans sr),hd]
    linarith only [a0,sr]
  have last : (d:ℝ)*((p:ℝ)*q) ≤ ((d:ℝ)+23)*10^(p+1) := by
    calc
      _ ≤ (d:ℝ)*((p:ℝ)*(x*(1+2/Real.log x))) :=
        Qa (Qa m8 a0.le) (Qi d)
      _ = (d:ℝ)*(1+2/Real.log x)*((p:ℝ)*x) := by ring
      _ ≤ ((d:ℝ)+23)*((p:ℝ)*x) := Qb hw (Xy a0 hx).le
      _ = _ := by rw [hc]
  exact_mod_cast last

end SquareWindow

theorem OMA.solution : OMA.R_oeis_a182750_R2.H1 :=
  SquareWindow.finish Six.prime_interval
