import OMAReductions.R_arxiv_2504_17184_R1
import Mathlib

/-!
# A prime certificate in every stiffness order above ten

Source: https://arxiv.org/abs/2504.17184 (Bannai, Kurihara and Nozaki).
Credit: @damred. This proves H3 in @pmaster's merged reduction R1 (#159591).
The divisor and splitting tests, including the 16 small (order, prime)
pairs, come from that reduction. No explicit prime number theorem is needed.

For a large order r, choose m just above r/102. The interval (102m,120m]
is wider than the interval in the paper proof in R1. Within it, the bad
divisor tests lie on at most 4900 rational rays: both candidate divisors
would be proper fractions of p-1 with denominators less than 70.
A log-factorial detector proves there are more than 4900 primes in the
interval. Its coefficients were found by integer linear optimization,
but only a period of 2040 integer values and elementary log inequalities
enter the proof.

For smaller orders we verify a descending chain of prime intervals and
singletons. The 16 exceptions use synthetic division over the prime
field: finding a nonconstant remainder polynomial with no root rules
out splitting. All finite tests run in the kernel.
-/

namespace StiffOrder

open Finset Polynomial
open ArithmeticFunction hiding log id
open Chebyshev

noncomputable section

/-- The sum of log(k) from 1 to n. -/
def L (n : ℕ) : ℝ := ∑ i ∈ range n, Real.log ↑(i+1)

theorem L_eq {n M : ℕ} (h : n ≤ M) :
    L n = ∑ q ∈ Ioc 0 M, Λ q * (↑(n / q) : ℝ) := by
  unfold L
  simp_rw [← ArithmeticFunction.vonMangoldt_sum]
  calc
    _ = ∑ i ∈ range n, ∑ q ∈ Ioc 0 M, if q ∣ i+1 then Λ q else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      congr 1
      ext q
      simp only [Nat.mem_divisors, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_true,
        mem_filter, mem_Ioc]
      exact ⟨fun hq ↦ ⟨⟨Nat.pos_of_dvd_of_pos hq (by omega),
        (Nat.le_of_dvd (by omega) hq).trans ((mem_range.mp hi).trans_le h)⟩, hq⟩, And.right⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul, mul_comm]

theorem L_approx (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ L n ∧
    L n ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [L]
  | succ n hn ih =>
    have hn0 : (0:ℝ)<n := by exact_mod_cast hn
    have hlog := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    have hlog' := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at hlog
    rw [Real.log_div hn0.ne' (by positivity)] at hlog'
    have hl : L (n+1) = L n + Real.log (↑n+1) := by simp [L,sum_range_succ]
    rw [hl, Nat.cast_succ]
    field_simp at hlog hlog'
    constructor <;> nlinarith [ih.1, ih.2]

/-- The floor-function detector at scale 2040. -/
def W (j : ℕ) : ℤ :=
  (↑(j / 2040) : ℤ) + (↑(j / 408) : ℤ) + (↑(j / 170) : ℤ) - (↑(j / 120) : ℤ) + (↑(j / 102) : ℤ) - (↑(j / 85) : ℤ) + (↑(j / 60) : ℤ) - (↑(j / 51) : ℤ) + (↑(j / 40) : ℤ) - (↑(j / 34) : ℤ) - (↑(j / 20) : ℤ) + (↑(j / 17) : ℤ)

set_option maxHeartbeats 1200000 in
theorem W_period (j : ℕ) : W j = W (j % 2040) := by
  let t := j % 2040
  let a := j / 2040
  have hj : j = t + 2040 * a := (Nat.mod_add_div j 2040).symm
  change W j = W t
  rw [hj]
  unfold W
  omega

theorem W_test (j : Fin 2040) :
    W j ≤ if 17 ≤ j.val ∧ j.val < 20 then 1 else 0 := by
  revert j
  decide +kernel

theorem W_upper (j : ℕ) : W j ≤ 1 := by
  rw [W_period]
  have h := W_test ⟨j%2040, Nat.mod_lt _ (by decide)⟩
  split_ifs at h <;> exact h.trans (by decide)

theorem W_out {j : ℕ} (hj : j < 2040) (h : ¬ (17 ≤ j ∧ j < 20)) : W j ≤ 0 := by
  have h' := W_test ⟨j,hj⟩
  exact h'.trans_eq (if_neg h)

/-- Logarithm of the factorial ratio picked out by W. -/
def E (m : ℕ) : ℝ :=
  L (1 * m) + L (5 * m) + L (12 * m) - L (17 * m) + L (20 * m) - L (24 * m) + L (34 * m) - L (40 * m) + L (51 * m) - L (60 * m) - L (102 * m) + L (120 * m)

theorem coeff_gt :
    27 / 10 < 1 * Real.log 1 + 5 * Real.log 5 + 12 * Real.log 12 - 17 * Real.log 17 + 20 * Real.log 20 - 24 * Real.log 24 + 34 * Real.log 34 - 40 * Real.log 40 + 51 * Real.log 51 - 60 * Real.log 60 - 102 * Real.log 102 + 120 * Real.log 120 := by
  have hs :
      (2:ℝ)^4 * ((17:ℝ)^17 * (24:ℝ)^24 * (40:ℝ)^40 * (60:ℝ)^60 * (102:ℝ)^102) <
      (1:ℝ)^1 * (5:ℝ)^5 * (12:ℝ)^12 * (20:ℝ)^20 * (34:ℝ)^34 * (51:ℝ)^51 * (120:ℝ)^120 := by norm_num
  have h := Real.log_lt_log (by positivity) hs
  simp (disch := positivity) only [Real.log_mul, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Real.log_two_gt_d9]

set_option maxHeartbeats 1500000 in
theorem E_lower (m : ℕ) (hm : 1 ≤ m) :
    27/10 * (m:ℝ) - 5 * Real.log (120*m) ≤ E m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have f1 := (L_approx (1*m) (by omega)).1
  have f5 := (L_approx (5*m) (by omega)).1
  have f12 := (L_approx (12*m) (by omega)).1
  have f17 := (L_approx (17*m) (by omega)).2
  have f20 := (L_approx (20*m) (by omega)).1
  have f24 := (L_approx (24*m) (by omega)).2
  have f34 := (L_approx (34*m) (by omega)).1
  have f40 := (L_approx (40*m) (by omega)).2
  have f51 := (L_approx (51*m) (by omega)).1
  have f60 := (L_approx (60*m) (by omega)).2
  have f102 := (L_approx (102*m) (by omega)).2
  have f120 := (L_approx (120*m) (by omega)).1
  have g17 := Real.log_le_log (show 0 < (17:ℝ) * m by positivity) (show (17:ℝ) * m ≤ 120 * m by linarith)
  have g24 := Real.log_le_log (show 0 < (24:ℝ) * m by positivity) (show (24:ℝ) * m ≤ 120 * m by linarith)
  have g40 := Real.log_le_log (show 0 < (40:ℝ) * m by positivity) (show (40:ℝ) * m ≤ 120 * m by linarith)
  have g60 := Real.log_le_log (show 0 < (60:ℝ) * m by positivity) (show (60:ℝ) * m ≤ 120 * m by linarith)
  have g102 := Real.log_le_log (show 0 < (102:ℝ) * m by positivity) (show (102:ℝ) * m ≤ 120 * m by linarith)
  have hi := mul_lt_mul_of_pos_right coeff_gt m0
  unfold E
  push_cast at *
  simp (disch := positivity) only [Real.log_mul] at *
  linarith

theorem floor_scale (m q d k : ℕ) (h : d * k = 2040) :
    (2040*m/q) / d = (k*m) / q := by
  have hd : 0 < d := by
    by_contra! h'
    rw [show d = 0 by omega, zero_mul] at h
    omega
  rw [Nat.div_div_eq_div_mul, mul_comm q, ← h, mul_assoc,
    Nat.mul_div_mul_left _ _ hd]

set_option maxHeartbeats 1800000 in
theorem E_eq (m : ℕ) :
    E m = ∑ q ∈ Ioc 0 (120*m), Λ q * (W (2040*m/q) : ℝ) := by
  unfold E
  rw [L_eq (n:=1*m) (M:=120*m) (by omega),
    L_eq (n:=5*m) (M:=120*m) (by omega),
    L_eq (n:=12*m) (M:=120*m) (by omega),
    L_eq (n:=17*m) (M:=120*m) (by omega),
    L_eq (n:=20*m) (M:=120*m) (by omega),
    L_eq (n:=24*m) (M:=120*m) (by omega),
    L_eq (n:=34*m) (M:=120*m) (by omega),
    L_eq (n:=40*m) (M:=120*m) (by omega),
    L_eq (n:=51*m) (M:=120*m) (by omega),
    L_eq (n:=60*m) (M:=120*m) (by omega),
    L_eq (n:=102*m) (M:=120*m) (by omega),
    L_eq (n:=120*m) (M:=120*m) (by omega)]
  simp only [W,floor_scale m _ 2040 1 (by decide),
    floor_scale m _ 408 5 (by decide),
    floor_scale m _ 170 12 (by decide),
    floor_scale m _ 120 17 (by decide),
    floor_scale m _ 102 20 (by decide),
    floor_scale m _ 85 24 (by decide),
    floor_scale m _ 60 34 (by decide),
    floor_scale m _ 51 40 (by decide),
    floor_scale m _ 40 51 (by decide),
    floor_scale m _ 34 60 (by decide),
    floor_scale m _ 20 102 (by decide),
    floor_scale m _ 17 120 (by decide), Int.cast_add, Int.cast_sub, Int.cast_natCast,
    mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]

theorem W_bound (m q : ℕ) (hq : 0 < q) :
    (W (2040*m/q) : ℝ) ≤ (if q ≤ m then 1 else 0) + (if 102*m < q then 1 else 0) := by
  have w : (W (2040*m/q) : ℝ) ≤ 1 := by exact_mod_cast W_upper _
  by_cases h : q ≤ m
  · rw [if_pos h]
    split <;> linarith
  rw [if_neg h, zero_add]
  split
  · exact w
  next h' =>
    have hj : 2040*m/q < 2040 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
    have hk : 20 ≤ 2040*m/q := by rw [Nat.le_div_iff_mul_le hq]; omega
    exact_mod_cast W_out hj (by omega)

theorem E_upper (m : ℕ) :
    E m ≤ psi m + (psi ↑(120*m) - psi ↑(102*m)) := by
  rw [E_eq]
  calc
    _ ≤ ∑ q ∈ Ioc 0 (120*m), Λ q * ((if q ≤ m then 1 else 0) +
        (if 102*m < q then 1 else 0)) := by
      exact sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
        (W_bound m q (mem_Ioc.mp hq).1) ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, ← sum_filter,
        psi, Nat.floor_natCast]
      have f : {q ∈ Ioc 0 (120*m) | q ≤ m} = Ioc 0 m := by
        ext q
        simp only [mem_filter,mem_Ioc]
        omega
      have f' : {q ∈ Ioc 0 (120*m) | 102*m < q} =
          Ioc 0 (120*m) \ Ioc 0 (102*m) := by
        ext q
        simp only [mem_filter,mem_Ioc,mem_sdiff]
        omega
      have sub : Ioc 0 (102*m) ⊆ Ioc 0 (120*m) := by
        intro i hi
        simp only [mem_Ioc] at *
        omega
      rw [f,f', sum_sdiff_eq_sub sub]

def primeBand (m : ℕ) := (Ioc (102*m) (120*m)).filter Nat.Prime

theorem theta_diff (m : ℕ) :
    theta ↑(120*m) - theta ↑(102*m) = ∑ q ∈ primeBand m, Real.log ↑q := by
  have hs : {q ∈ Ioc 0 (102*m) | Nat.Prime q} ⊆ {q ∈ Ioc 0 (120*m) | Nat.Prime q} := by
    intro i hi
    simp only [mem_filter,mem_Ioc] at *
    exact ⟨by omega,hi.2⟩
  unfold theta
  simp only [Nat.floor_natCast]
  rw [← sum_sdiff_eq_sub hs]
  congr 1
  ext q
  simp only [primeBand,mem_sdiff,mem_filter,mem_Ioc]
  grind

theorem bound_sqrt {x : ℝ} (hx : 262144 ≤ x) : 512 ≤ Real.sqrt x := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]
  linarith

theorem log_scale {x : ℝ} (hx : 262144 ≤ x) :
    Real.log (120*x) ≤ Real.sqrt x / 27 := by
  have h := bound_sqrt hx
  have hp : 0 < x := by linarith
  have h₁ : 0 < Real.sqrt x / (2:ℝ)^9 := by positivity
  have h₂ := Real.log_le_sub_one_of_pos h₁
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (by positivity)] at h₂
  have h₃ := Real.log_le_log (show 0 < (120:ℝ) * x by positivity)
    (show (120:ℝ) * x ≤ 2^7 * x by linarith)
  rw [Real.log_mul (show (2:ℝ)^7 ≠ 0 by positivity) hp.ne', Real.log_pow] at h₃
  norm_num only [Nat.cast_ofNat] at h₂ h₃
  linarith only [Real.log_two_lt_d9,h₂,h₃,h]

theorem psi_tail {x : ℝ} (hx : 262144 ≤ x) : psi x ≤ (3/2)*x := by
  have hp : 1 ≤ x := by linarith
  have h := (Real.log_le_log (by linarith : 0 < x)
    (show x ≤ 120*x by linarith)).trans (log_scale hx)
  have h₁ : Real.log 4 ≤ (7:ℝ)/5 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have h₂ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ x)
  linarith only [Real.sq_sqrt (show 0 ≤ x by linarith),h₂,h₃,psi_le hp,hp]

theorem psi_gap {x : ℝ} (hx : 262144 ≤ x) :
    psi (120*x) - theta (120*x) ≤ (22/27)*x := by
  have hp : 1 ≤ 120*x := by linarith
  have hi : Real.sqrt (120*x) ≤ 11*Real.sqrt x := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith)]⟩
  apply (le_abs_self _).trans ((abs_psi_sub_theta_le_sqrt_mul_log hp).trans ?_)
  have hlog := Real.log_nonneg hp
  have hh := mul_le_mul hi (log_scale hx) hlog (by positivity)
  linarith only [Real.sq_sqrt (show 0 ≤ x by linarith),hh]

theorem opp_cost {x : ℝ} (hx : 262144 ≤ x) :
    4905 * Real.log (120*x) < (27/10)*x - (3/2)*x - (22/27)*x := by
  have h := bound_sqrt hx
  have h' := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg x)
  have eq := Real.sq_sqrt (show 0 ≤ x by linarith)
  linarith only [hx,h,h',eq,log_scale hx]

/-- This lower bound only serves to avoid a bounded number of rational rays. -/
theorem many (m : ℕ) (hm : 262144 ≤ m) : 4900 < (primeBand m).card := by
  by_contra! hh
  have h : (262144 : ℝ) ≤ m := by exact_mod_cast hm
  have hsum : theta ↑(120*m) - theta ↑(102*m) ≤ 4900 * Real.log (120*m) := by
    rw [theta_diff]
    calc
      _ ≤ ∑ _q ∈ primeBand m, Real.log (120*m) := by
        apply sum_le_sum
        intro q hq
        have hn := mem_Ioc.mp (mem_filter.mp hq).1
        exact Real.log_le_log (by exact_mod_cast (show 0<q by omega))
          (by exact_mod_cast hn.2)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (Real.log_nonneg (by linarith))
  have uv := E_upper m
  have vu := E_lower m (by omega)
  have ge : theta ↑(102*m) ≤ psi ↑(102*m) := by
    rw [← sub_nonneg, psi_sub_theta_eq_sum_not_prime]
    exact sum_nonneg fun q _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  push_cast at hsum uv ge
  linarith only [hsum,uv,vu,ge,psi_tail h,psi_gap h,opp_cost h]

/-- The divisibility alternative in the problem, using n, k, p. -/
def Witness (n k p i : ℕ) : Prop :=
  ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1

def rays (n e N : ℕ) :=
  ((range N) ×ˢ (range N)).image fun z =>
    1 + 2 * (2*n+e) * z.1 * z.2 / (z.1*z.2+2*z.1+2*z.2)

theorem ray_count (n e : ℕ) : (rays n e 70).card ≤ 4900 := by
  unfold rays
  apply card_image_le.trans
  rw [card_product,card_range]

theorem div_third {d n p : ℕ} (hn : 2*n < p-1) (_h₁ : 4 ≤ p)
    (hd : d ≤ n) (hw : 2 ≤ d → d ∣ p-1) : 3*d ≤ p-1 := by
  by_cases he : 2 ≤ d
  · obtain ⟨a,ha⟩ := hw he
    have h : 3 ≤ a := by
      by_contra! h'
      have := Nat.mul_le_mul_left d (show a ≤ 2 by omega)
      omega
    rw [ha, mul_comm]
    exact Nat.mul_le_mul_left _ h
  omega

theorem ray_formula {n e p i k N : ℕ} (hN : N = 70)
    (hi : k < i) (hi' : i < n) (hk : 2*(n+k+e) = p-1)
    (hd : n-i ∣ p-1) (he : i-k ∣ p-1)
    (hd' : p-1 < (n-i)*70) (he' : p-1 < (i-k)*70) : p ∈ rays n e N := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := he
  have hp : 1 < p := by omega
  have ha₀ : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, mul_zero] at ha
    omega
  have ha' : a < N := by
    rw [hN]
    by_contra! h
    have := Nat.mul_le_mul_left (n-i) h
    omega
  have hb' : b < N := by
    rw [hN]
    by_contra! h
    have := Nat.mul_le_mul_left (i-k) h
    omega
  refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨mem_range.mpr ha',mem_range.mpr hb'⟩,?_⟩
  dsimp only
  have add : p-1 + 2*(n-i) + 2*(i-k) = 2*(2*n+e) := by omega
  have key : 2*(2*n+e)*a*b = (p-1)*(a*b+2*a+2*b) := by
    rw [← add]
    calc
      _ = (p-1)*(a*b) + (i-k)*b*(2*a) + (n-i)*a*(2*b) := by ring
      _ = _ := by rw [← ha,← hb];ring
  rw [key, Nat.mul_div_cancel _ (by positivity)]
  omega

set_option maxHeartbeats 900000 in
theorem band_good {n e m p uB : ℕ} (ub : uB = 70) (hm : 262144 ≤ m)
    (h : m = (2*n+4)/102+1) (he : e ≤ 1)
    (hp : p ∈ primeBand m) (hex : p ∉ rays n e uB) :
    let N := (p-1)/2-e
    let k := N-n
    3 < p ∧ 2*n+2*e-1 < p ∧ 1 ≤ k ∧ 2*n < p-1 ∧ 2*k+3 < n ∧ p < 3*n ∧
      ∀ i : ℕ, i ≤ N → Witness n k p i := by
  intro N k
  obtain ⟨hband,hpr⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hband
  have odd := hpr.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := odd
  have hN : N + e = (p-1)/2 := by unfold N; omega
  have hk : k+n=N := by unfold k;omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro i hi
  by_contra hw
  have a₀ : 2 ≤ n-i → n-i ∣ p-1 := fun hd ↦
    Classical.byContradiction fun hh ↦ hw ⟨n-i,hd,by omega,Or.inl (by omega),hh⟩
  have b₀ : 2 ≤ i-k → i-k ∣ p-1 := fun hd ↦
    Classical.byContradiction fun hh ↦ hw ⟨i-k,hd,by omega,Or.inr (by omega),hh⟩
  have ad := div_third (n:=n) (by omega) (by omega) (by omega) a₀
  have bd := div_third (n:=n) (by omega) (by omega) (by omega) b₀
  exact hex (ray_formula (i:=i) (k:=k) (n:=n) (p:=p) (e:=e) ub (by omega) (by omega) (by omega)
    (a₀ (by omega)) (b₀ (by omega)) (by omega) (by omega))

def Good (r p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ 2*(r/2)+2*(r%2)-1 < p ∧
    let N := (p-1)/2-r%2
    let k := N-r/2
    1 ≤ k ∧ 2*(r/2) < p-1 ∧ 2*k+3 < r/2 ∧ p < 3*(r/2) ∧
      (10*(p-1) < 21*(r/2-k) ∨ ∀ i : ℕ, i ≤ N → Witness (r/2) k p i)

theorem large (r : ℕ) (hr : 26738688 ≤ r) : ∃ p, Good r p := by
  let m := (2*(r/2)+4)/102+1
  have hm : 262144 ≤ m := by unfold m;omega
  generalize ub : 70 = uB
  have hlt : (rays (r/2) (r%2) uB).card < (primeBand m).card := by
    rw [← ub]
    exact lt_of_le_of_lt (ray_count (r/2) (r%2)) (many m hm)
  obtain ⟨p,hp,hex⟩ := not_subset.mp (mt card_le_card hlt.not_ge)
  have key := band_good (uB:=uB) ub.symm hm rfl (by omega : r%2 ≤ 1) hp hex
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := key
  exact ⟨p,(mem_filter.mp hp).2,h₁,h₂,h₃,h₄,h₅,h₆,Or.inr h₇⟩

/-- A bounded Boolean check evaluated only on closed data. -/
def allLt (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allLt f n

theorem allLt_ok {f : ℕ → Bool} {n : ℕ}
    (h : allLt f n = true) {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLt,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
    · exact e.symm ▸ h.1
    exact ih h.2 lt

def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && allLt (fun i => p % (i+2) != 0) (Nat.sqrt p - 1)

theorem trial_ok {p : ℕ} (h : trial p = true) : p.Prime := by
  rw [trial,Bool.and_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h.1,?_⟩
  intro d hd hu hdvd
  have bad := allLt_ok h.2 (show d-2 < Nat.sqrt p - 1 by omega)
  simp only [Nat.sub_add_cancel hd,Nat.mod_eq_zero_of_dvd hdvd,bne_self_eq_false] at bad
  contradiction

def obstruction (n k p i : ℕ) : Bool :=
  (decide (2 ≤ n-i) && ((p-1) % (n-i) != 0)) ||
    (decide (2 ≤ i-k) && ((p-1) % (i-k) != 0))

theorem obstruction_ok {n k p i : ℕ} (hi : i ≤ n+k)
    (h : obstruction n k p i = true) : Witness n k p i := by
  simp only [obstruction,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    bne_iff_ne] at h
  rcases h with h|h
  · exact ⟨n-i,h.1,by omega, Or.inl (by omega),fun d ↦ h.2 (Nat.mod_eq_zero_of_dvd d)⟩
  · exact ⟨i-k,h.1,by omega, Or.inr (by omega),fun d ↦ h.2 (Nat.mod_eq_zero_of_dvd d)⟩

/-- A row certifies an entire interval, or a singleton for which the
stronger divisor test succeeds. -/
def row (p a b : ℕ) : Bool :=
  trial p &&
    (decide (33 ≤ a ∧ 41*(p-1) < 42*a ∧ b+4 < p) ||
      (decide (a = b ∧ 3 < p ∧ 2*(a/2)+2*(a%2)-1 < p ∧
        2*(a/2) < p-1 ∧ p < 3*(a/2)) &&
      let N := (p-1)/2-a%2
      let k := N-a/2
      decide (1 ≤ k ∧ 2*k+3 < a/2) && allLt (obstruction (a/2) k p) (N+1)))

theorem row_ok {p a b r : ℕ} (h : row p a b = true) (lo : a ≤ r) (hi : r ≤ b) :
    Good r p := by
  simp only [row,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have hp := trial_ok h.1
  rcases h.2 with hf | hf
  · have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := hodd
    have h : 10*(p-1) < 21*(r/2 - ((p-1)/2-r%2-r/2)) := by omega
    exact ⟨hp,by omega,by omega,by omega,by omega,by omega,by omega,Or.inl h⟩
  · have e : r = a := by omega
    subst r
    refine ⟨hp,by omega,by omega,by omega,by omega,by omega,by omega,Or.inr ?_⟩
    intro i hi'
    exact obstruction_ok (by omega) (allLt_ok hf.2.2 (Nat.lt_succ_of_le hi'))

def chain (a b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (b < a)
  | (p,c) :: qs => row p c b && chain a (c-1) qs

theorem chain_ok (a b : ℕ) (qs : List (ℕ × ℕ)) (h : chain a b qs = true)
    {r : ℕ} (lo : a ≤ r) (hi : r ≤ b) : ∃ p, Good r p := by
  induction qs generalizing b with
  | nil =>
    rw [chain,decide_eq_true_eq] at h
    omega
  | cons q qs ih =>
    obtain ⟨p,c⟩ := q
    rw [chain,Bool.and_eq_true] at h
    by_cases hr : c ≤ r
    · exact ⟨p,row_ok h.1 hr hi⟩
    exact ih _ h.2 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment0 {r : ℕ} (lo : 23703612 ≤ r) (hi : r ≤ 26738687) : ∃ p, Good r p := by
  exact chain_ok 23703612 26738687
    [(26738717,26102080),(26102101,25480622),(25480633,24873951),(24873973,24281735),(24281749,23703612)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment1 {r : ℕ} (lo : 21013016 ≤ r) (hi : r ≤ 23703611) : ∃ p, Good r p := by
  exact chain_ok 21013016 23703611
    [(23703619,23139247),(23139257,22588322),(22588333,22050515),(22050533,21525520),(21525529,21013016)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment2 {r : ℕ} (lo : 18627833 ≤ r) (hi : r ≤ 21013015) : ∃ p, Good r p := by
  exact chain_ok 18627833 21013015
    [(21013021,20512711),(20512717,20024319),(20024327,19547557),(19547573,19082154),(19082171,18627833)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment3 {r : ℕ} (lo : 16120285 ≤ r) (hi : r ≤ 18627832) : ∃ p, Good r p := by
  exact chain_ok 16120285 18627832
    [(18627841,18184321),(18184333,17751372),(17751403,17328750),(17328761,16916171),(16916177,16513410),(16513463,16120285)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment4 {r : ℕ} (lo : 13950260 ≤ r) (hi : r ≤ 16120284) : ∃ p, Good r p := by
  exact chain_ok 13950260 16120284
    [(16120297,15736480),(15736489,15361810),(15361817,14996059),(14996077,14639027),(14639039,14290490),(14290511,13950260)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment5 {r : ℕ} (lo : 11784900 ≤ r) (hi : r ≤ 13950259) : ∃ p, Good r p := by
  exact chain_ok 11784900 13950259
    [(13950269,13618119),(13618123,13293882),(13293887,12977365),(12977369,12668384),(12668399,12366770),(12366779,12072331),
      (12072337,11784900)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment6 {r : ℕ} (lo : 9955718 ≤ r) (hi : r ≤ 11784899) : ∃ p, Good r p := by
  exact chain_ok 9955718 11784899
    [(11784919,11504325),(11504333,11230420),(11230441,10963049),(10963081,10702055),(10702079,10447267),(10447271,10198526),
      (10198541,9955718)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment7 {r : ℕ} (lo : 8210210 ≤ r) (hi : r ≤ 9955717) : ∃ p, Good r p := by
  exact chain_ok 8210210 9955717
    [(9955723,9718682),(9718727,9487328),(9487337,9261448),(9261457,9040946),(9040961,8825700),(8825711,8615575),
      (8615587,8410454),(8410459,8210210)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment8 {r : ℕ} (lo : 6609597 ≤ r) (hi : r ≤ 8210209) : ∃ p, Good r p := by
  exact chain_ok 6609597 8210209
    [(8210239,8014757),(8014777,7823949),(7823969,7637684),(7637711,7455860),(7455893,7278371),(7278377,7105082),
      (7105093,6935924),(6935941,6770799),(6770807,6609597)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment9 {r : ℕ} (lo : 5321119 ≤ r) (hi : r ≤ 6609596) : ∃ p, Good r p := by
  exact chain_ok 5321119 6609596
    [(6609601,6452229),(6452249,6298624),(6298639,6148671),(6148691,6002293),(6002357,5859443),(5859487,5719975),
      (5720017,5583826),(5583833,5450884),(5450903,5321119)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment10 {r : ℕ} (lo : 4082251 ≤ r) (hi : r ≤ 5321118) : ∃ p, Good r p := by
  exact chain_ok 4082251 5321118
    [(5321143,5194449),(5194457,5070779),(5070809,4950075),(4950103,4832243),(4832257,4717203),(4717213,4604898),
      (4604903,4495262),(4495289,4388258),(4388269,4283786),(4283801,4181805),(4181819,4082251)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment11 {r : ℕ} (lo : 3057265 ≤ r) (hi : r ≤ 4082250) : ∃ p, Good r p := by
  exact chain_ok 3057265 4082250
    [(4082257,3985060),(3985067,3890184),(3890189,3797565),(3797597,3707178),(3707189,3618922),(3618929,3532764),
      (3532769,3448655),(3448663,3366552),(3366557,3286400),(3286427,3208178),(3208193,3131807),(3131833,3057265)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment12 {r : ℕ} (lo : 2182007 ≤ r) (hi : r ≤ 3057264) : ∃ p, Good r p := by
  exact chain_ok 2182007 3057264
    [(3057281,2984488),(2984521,2913461),(2913487,2844118),(2844133,2776415),(2776421,2710315),(2710321,2645789),
      (2645809,2582813),(2582837,2521340),(2521361,2461328),(2461337,2402733),(2402747,2345538),(2345543,2289696),
      (2289739,2235221),(2235227,2182007)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment13 {r : ℕ} (lo : 1448800 ≤ r) (hi : r ≤ 2182006) : ∃ p, Good r p := by
  exact chain_ok 1448800 2182006
    [(2182021,2130068),(2130101,2079384),(2079401,2029891),(2029921,1981589),(1981597,1934416),(1934437,1888379),
      (1888399,1843437),(1843447,1799555),(1799563,1756716),(1756747,1714919),(1714931,1674099),(1674107,1634247),
      (1634257,1595346),(1595357,1557372),(1557377,1520296),(1520329,1484130),(1484137,1448800)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment14 {r : ℕ} (lo : 873697 ≤ r) (hi : r ≤ 1448799) : ∃ p, Good r p := by
  exact chain_ok 873697 1448799
    [(1448819,1414323),(1414331,1380656),(1380671,1347797),(1347817,1315726),(1315747,1284419),(1284427,1253845),
      (1253849,1223995),(1224029,1194885),(1194889,1166439),(1166453,1138680),(1138703,1111591),(1111637,1085169),
      (1085179,1059341),(1059349,1034126),(1034147,1009524),(1009531,985494),(985499,962034),(962041,939135),
      (939157,916796),(916831,895001),(895007,873697)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment15 {r : ℕ} (lo : 445231 ≤ r) (hi : r ≤ 873696) : ∃ p, Good r p := by
  exact chain_ok 445231 873696
    [(873707,852904),(852913,832605),(832613,812788),(812807,793454),(793487,774594),(774601,756158),
      (756167,738163),(738173,720597),(720607,703449),(703459,686710),(686723,670372),(670379,654417),
      (654421,638839),(638857,623646),(623653,608804),(608819,594323),(594329,580178),(580183,566369),
      (566387,552901),(552913,539748),(539761,526909),(526913,514367),(514379,502131),(502141,490185),
      (490201,478529),(478571,467176),(467183,456059),(456091,445231)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment16 {r : ℕ} (lo : 162126 ≤ r) (hi : r ≤ 445230) : ∃ p, Good r p := by
  exact chain_ok 162126 445230
    [(445261,434659),(434683,424333),(424339,414235),(414241,404378),(404387,394758),(394787,385387),
      (385391,376215),(376231,367273),(367277,358532),(358541,350004),(350029,341695),(341701,333565),
      (333581,325638),(325643,317889),(317903,310333),(310357,302967),(302971,295757),(295769,288726),
      (288731,281856),(281867,275155),(275159,268607),(268613,262217),(262231,255987),(256019,249923),
      (249943,243992),(244003,238193),(238201,232529),(232549,227012),(227027,221621),(221653,216375),
      (216379,211227),(211231,206201),(206209,201299),(201307,196514),(196519,191840),(191861,187292),
      (187303,182843),(182851,178497),(178501,174251),(174257,170108),(170123,166072),(166081,162126)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment17 {r : ℕ} (lo : 32631 ≤ r) (hi : r ≤ 162125) : ∃ p, Good r p := by
  exact chain_ok 32631 162125
    [(162143,158282),(158293,154524),(154543,150863),(150869,147276),(147283,143776),(143791,140367),
      (140381,137038),(137077,133813),(133831,130644),(130649,127538),(127549,124512),(124529,121564),
      (121571,118676),(118681,115855),(115859,113100),(113111,110417),(110431,107801),(107827,105259),
      (105263,102756),(102761,100314),(100333,97944),(97961,95628),(95633,93356),(93371,91147),
      (91151,88980),(88993,86874),(86923,84853),(84857,82836),(82847,80874),(80897,78970),
      (78977,77096),(77101,75265),(75269,73476),(73483,71733),(71741,70032),(70039,68371),
      (68389,66760),(66791,65200),(65213,63660),(63667,62151),(62171,60690),(60703,59257),
      (59263,57852),(57859,56481),(56489,55144),(55163,53849),(53857,52574),(52579,51327),
      (51341,50118),(50123,48929),(48947,47781),(47791,46653),(46663,45552),(45557,44472),
      (44483,43423),(43427,42393),(42397,41387),(41399,40413),(40423,39460),(39499,38558),
      (38567,37648),(37657,36760),(36767,35891),(35897,35042),(35051,34216),(34231,33416),
      (33427,32631)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment18 {r : ℕ} (lo : 6846 ≤ r) (hi : r ≤ 32630) : ∃ p, Good r p := by
  exact chain_ok 6846 32630
    [(32647,31869),(31873,31114),(31121,30380),(30389,29665),(29669,28962),(28979,28289),
      (28297,27623),(27631,26973),(26981,26338),(26347,25719),(25733,25120),(25127,24528),
      (24533,23948),(23957,23386),(23399,22841),(22853,22308),(22343,21811),(21817,21297),
      (21313,20805),(20809,20313),(20323,19839),(19843,19370),(19379,18917),(18947,18495),
      (18503,18062),(18077,17646),(17657,17236),(17257,16846),(16871,16469),(16477,16084),
      (16091,15707),(15727,15352),(15359,14993),(15013,14655),(14669,14319),(14323,13982),
      (13997,13663),(13669,13343),(13367,13048),(13063,12752),(12757,12453),(12457,12160),
      (12197,11906),(11923,11639),(11657,11379),(11383,11112),(11117,10852),(10859,10600),
      (10607,10354),(10369,10122),(10133,9891),(9901,9665),(9677,9446),(9461,9235),
      (9239,9019),(9029,8814),(8819,8609),(8623,8417),(8423,8222),(8231,8035),
      (8039,7847),(7853,7666),(7673,7490),(7499,7320),(7331,7156),(7177,7006),
      (7013,6846)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment19 {r : ℕ} (lo : 1668 ≤ r) (hi : r ≤ 6845) : ∃ p, Good r p := by
  exact chain_ok 1668 6845
    [(6857,6693),(6701,6541),(6547,6391),(6397,6244),(6257,6108),(6113,5967),
      (5981,5838),(5843,5703),(5711,5575),(5581,5448),(5471,5340),(5347,5219),
      (5227,5102),(5107,4985),(4993,4874),(4889,4772),(4783,4669),(4673,4561),
      (4567,4458),(4463,4356),(4363,4259),(4271,4169),(4177,4077),(4091,3993),
      (4001,3905),(3911,3817),(3821,3730),(3739,3650),(3659,3571),(3581,3495),
      (3499,3415),(3433,3351),(3359,3279),(3299,3220),(3229,3152),(3163,3087),
      (3109,3035),(3041,2968),(2999,2927),(2939,2869),(2879,2810),(2819,2751),
      (2767,2701),(2707,2642),(2647,2584),(2591,2529),(2539,2478),(2503,2443),
      (2447,2388),(2393,2336),(2341,2285),(2293,2238),(2243,2189),(2203,2150),
      (2161,2109),(2113,2062),(2069,2019),(2027,1978),(1987,1939),(1949,1902),
      (1907,1861),(1867,1822),(1831,1787),(1801,1758),(1777,1734),(1741,1699),
      (1709,1668)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment20 {r : ℕ} (lo : 616 ≤ r) (hi : r ≤ 1667) : ∃ p, Good r p := by
  exact chain_ok 616 1667
    [(1693,1652),(1657,1617),(1621,1582),(1597,1559),(1567,1529),(1543,1506),
      (1511,1475),(1481,1445),(1451,1416),(1423,1389),(1399,1365),(1373,1340),
      (1361,1328),(1361,1327),(1361,1326),(1361,1325),(1327,1324),(1327,1323),
      (1327,1295),(1301,1270),(1277,1246),(1259,1229),(1237,1207),(1213,1184),
      (1193,1164),(1171,1143),(1151,1123),(1129,1102),(1109,1082),(1087,1061),
      (1069,1043),(1049,1024),(1031,1006),(1013,988),(997,973),(977,953),
      (967,944),(953,930),(937,914),(919,897),(907,885),(887,884),
      (887,883),(887,865),(877,856),(863,842),(853,832),(839,819),
      (823,803),(809,789),(797,778),(787,768),(773,754),(761,742),
      (751,733),(739,721),(727,709),(719,701),(709,692),(701,684),
      (691,674),(683,666),(673,657),(661,645),(653,637),(641,625),
      (631,616)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment21 {r : ℕ} (lo : 364 ≤ r) (hi : r ≤ 615) : ∃ p, Good r p := by
  exact chain_ok 364 615
    [(619,615),(619,604),(613,598),(607,592),(599,584),(593,578),
      (587,573),(577,563),(569,555),(563,549),(557,543),(547,534),
      (541,528),(541,527),(541,526),(541,525),(541,524),(541,523),
      (541,522),(541,521),(523,520),(523,519),(523,510),(521,508),
      (521,507),(509,506),(509,505),(509,496),(503,491),(499,487),
      (491,479),(487,475),(479,467),(479,466),(479,465),(467,464),
      (467,463),(467,455),(461,450),(457,446),(449,445),(449,438),
      (443,432),(439,428),(433,422),(431,420),(431,419),(421,418),
      (421,417),(421,411),(419,409),(419,408),(419,407),(409,406),
      (409,405),(409,399),(401,398),(401,397),(401,391),(397,387),
      (389,386),(389,385),(389,379),(383,373),(379,370),(373,369),
      (373,364)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment22 {r : ℕ} (lo : 253 ≤ r) (hi : r ≤ 363) : ∃ p, Good r p := by
  exact chain_ok 253 363
    [(367,363),(367,358),(367,357),(359,356),(359,355),(359,350),
      (353,349),(353,344),(349,340),(347,338),(347,337),(347,336),
      (347,335),(337,334),(337,333),(337,329),(331,328),(331,327),
      (331,323),(331,322),(331,321),(331,320),(331,319),(331,318),
      (331,317),(331,316),(331,315),(317,314),(317,313),(317,309),
      (313,305),(311,303),(307,299),(307,298),(307,297),(307,296),
      (307,295),(307,294),(307,293),(307,292),(307,291),(293,290),
      (293,289),(293,286),(293,285),(293,284),(293,283),(293,282),
      (293,281),(283,280),(283,279),(283,276),(281,274),(277,273),
      (277,270),(277,269),(271,268),(271,267),(271,264),(269,262),
      (269,261),(263,260),(263,259),(263,256),(263,255),(257,254),
      (257,253)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment23 {r : ℕ} (lo : 177 ≤ r) (hi : r ≤ 252) : ∃ p, Good r p := by
  exact chain_ok 177 252
    [(257,250),(257,249),(251,248),(251,247),(251,245),(251,244),
      (251,243),(251,242),(251,241),(251,240),(251,239),(241,238),
      (241,237),(241,235),(239,233),(239,232),(239,231),(233,230),
      (233,229),(233,227),(229,226),(229,225),(229,223),(227,221),
      (223,220),(223,219),(223,217),(223,216),(223,215),(223,214),
      (223,213),(223,212),(223,211),(223,210),(223,209),(211,208),
      (211,207),(211,206),(223,205),(211,204),(211,203),(211,202),
      (211,201),(211,200),(211,199),(211,198),(211,197),(199,196),
      (199,195),(199,194),(197,193),(197,192),(197,191),(193,190),
      (193,189),(193,188),(191,187),(191,186),(191,185),(191,184),
      (191,183),(191,182),(191,181),(191,180),(191,179),(181,178),
      (181,177)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment24 {r : ℕ} (lo : 110 ≤ r) (hi : r ≤ 176) : ∃ p, Good r p := by
  exact chain_ok 110 176
    [(181,176),(179,175),(179,174),(179,173),(179,172),(179,171),
      (173,170),(173,169),(173,168),(173,167),(173,166),(173,165),
      (167,164),(167,163),(167,162),(167,161),(163,160),(163,159),
      (163,158),(163,157),(163,156),(163,155),(157,154),(157,153),
      (157,152),(157,151),(157,150),(157,149),(151,148),(151,147),
      (149,146),(149,145),(149,144),(149,143),(149,142),(149,141),
      (149,140),(149,139),(149,138),(149,137),(139,136),(139,135),
      (137,134),(137,133),(137,132),(137,131),(137,130),(137,129),
      (131,128),(131,127),(131,126),(131,125),(127,124),(131,123),
      (127,122),(127,121),(127,120),(131,119),(127,118),(127,117),
      (127,116),(127,115),(131,114),(127,113),(131,112),(131,111),
      (113,110)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment25 {r : ℕ} (lo : 43 ≤ r) (hi : r ≤ 109) : ∃ p, Good r p := by
  exact chain_ok 43 109
    [(113,109),(113,108),(113,107),(109,106),(109,105),(107,104),
      (107,103),(107,102),(107,101),(103,100),(103,99),(101,98),
      (101,97),(101,96),(103,95),(97,94),(97,93),(101,92),
      (97,91),(97,90),(97,89),(101,88),(97,87),(89,86),
      (89,85),(89,84),(89,83),(89,82),(89,81),(83,80),
      (83,79),(83,78),(83,77),(79,76),(79,75),(79,74),
      (79,73),(79,72),(83,71),(73,70),(79,69),(71,68),
      (71,67),(71,66),(71,65),(67,64),(67,63),(67,62),
      (71,61),(67,60),(67,59),(61,58),(71,57),(59,56),
      (59,55),(59,54),(59,53),(59,52),(59,51),(53,50),
      (53,49),(53,48),(53,47),(53,46),(53,45),(47,44),
      (47,43)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment26 {r : ℕ} (lo : 33 ≤ r) (hi : r ≤ 42) : ∃ p, Good r p := by
  exact chain_ok 33 42
    [(47,42),(47,41),(43,40),(43,39),(47,38),(41,37),
      (47,36),(47,35),(47,34),(47,33)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment27 {r : ℕ} (lo : 26 ≤ r) (hi : r ≤ 26) : ∃ p, Good r p := by
  exact chain_ok 26 26
    [(29,26)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment28 {r : ℕ} (lo : 24 ≤ r) (hi : r ≤ 24) : ∃ p, Good r p := by
  exact chain_ok 24 24
    [(29,24)]
    (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem segment29 {r : ℕ} (lo : 17 ≤ r) (hi : r ≤ 20) : ∃ p, Good r p := by
  exact chain_ok 17 20
    [(23,20),(23,19),(23,18),(23,17)]
    (by decide +kernel) lo hi

/-- Descending coefficients over a prime field. -/
def poly (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | u :: l => C (↑u : ZMod p) * X ^ l.length + poly p l

/-- Synthetic division by X-a, with leading term u and remaining coefficients l. -/
def divide (p a : ℕ) (u : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([],u)
  | v :: l =>
    let d := divide p a ((u*a+v)%p) l
    (u :: d.1,d.2)

theorem cast_reduce (p n : ℕ) [NeZero p] :
    ((n % p : ℕ) : ZMod p) = (n : ZMod p) := by
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]

theorem divide_spec (p a u : ℕ) [NeZero p] (l : List ℕ) :
    let d := divide p a u l
    d.1.length = l.length ∧
    poly p (u :: l) = (X - C (↑a : ZMod p)) * poly p d.1 + C (↑d.2 : ZMod p) := by
  induction l generalizing u with
  | nil => simp [divide,poly]
  | cons v l ih =>
    obtain ⟨hl,he⟩ := ih ((u*a+v)%p)
    simp only [divide,List.length_cons,hl,poly]
    refine ⟨trivial,?_⟩
    rw [poly,cast_reduce,Nat.cast_add,Nat.cast_mul,map_add,map_mul] at he
    rw [pow_succ]
    linear_combination he

theorem poly_bound (p : ℕ) (l : List ℕ) :
    (poly p l).natDegree ≤ l.length - 1 := by
  induction l with
  | nil => simp [poly]
  | cons u l ih =>
    simp only [poly,List.length_cons,Nat.add_sub_cancel]
    apply natDegree_add_le_of_degree_le
    · exact natDegree_C_mul_X_pow_le _ _
    exact ih.trans (Nat.sub_le ..)

theorem poly_degree {p u : ℕ} [NeZero p] (l : List ℕ) (hlen : 1 ≤ l.length)
    (hu : u % p ≠ 0) : (poly p (u :: l)).degree ≠ 0 := by
  have hn : (u : ZMod p) ≠ 0 := by
    intro h
    exact hu (by rw [← ZMod.val_natCast,h,ZMod.val_zero])
  have hd : (poly p (u :: l)).natDegree = l.length := by
    rw [poly,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X_pow _ _ hn]
    rw [natDegree_C_mul_X_pow _ _ hn]
    exact (poly_bound p l).trans_lt (by omega)
  intro he
  have hzero : (poly p (u :: l)).natDegree = 0 := by
    simp [Polynomial.natDegree,he]
  omega

/-- Search the field in descending order and peel one linear factor, if any. -/
def firstHit (p u : ℕ) (l : List ℕ) : ℕ → Option (List ℕ)
  | 0 => none
  | a+1 =>
    let d := divide p a u l
    if d.2 % p = 0 then some d.1 else firstHit p u l a

theorem hit_ok {p u : ℕ} [Fact p.Prime] {l : List ℕ}
    (hf : (poly p (u :: l)).Splits) (t : ℕ) :
    match firstHit p u l t with
    | some v => (poly p v).Splits
    | none => ∀ a : ℕ, a < t → (poly p (u :: l)).eval (a : ZMod p) ≠ 0 := by
  induction t with
  | zero => simp [firstHit]
  | succ a ih =>
    have hd := (divide_spec p a u l).2
    rw [firstHit]
    by_cases h : (divide p a u l).2 % p = 0
    · rw [if_pos h]
      have h₀ : ((divide p a u l).2 : ZMod p) = 0 := by
        rw [← cast_reduce p (divide p a u l).2,h,Nat.cast_zero]
      rw [h₀,_root_.map_zero,add_zero] at hd
      rw [hd] at hf
      exact splits_X_sub_C_mul_iff.mp hf
    · rw [if_neg h]
      cases he : firstHit p u l a with
      | some v =>
        rw [he] at ih
        exact ih
      | none =>
        rw [he] at ih
        intro b hb
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with e|lt
        · subst b
          simp only [hd,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,zero_add]
          intro h₀
          exact h (by rw [← ZMod.val_natCast,h₀,ZMod.val_zero])
        exact ih b lt

def reject (p : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | t+1, u :: l =>
    match firstHit p u l p with
    | some v => reject p t v
    | none => decide (1 ≤ l.length) && (u % p != 0)
  | _+1, [] => false

theorem reject_ok {p : ℕ} [Fact p.Prime] {t : ℕ} {xs : List ℕ}
    (h : reject p t xs = true) : ¬ (poly p xs).Splits := by
  intro hf
  induction t generalizing xs with
  | zero => simp [reject] at h
  | succ t ih =>
    cases xs with
    | nil => simp [reject] at h
    | cons u l =>
      have hh := hit_ok hf p
      rw [reject] at h
      cases he : firstHit p u l p with
      | some v =>
        rw [he] at h hh
        exact ih h hh
      | none =>
        rw [he] at h hh
        simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
        obtain ⟨x,hx⟩ := hf.exists_eval_eq_zero (poly_degree l h.1 h.2)
        exact hh x.val x.val_lt (by rwa [ZMod.natCast_zmod_val])

def coeffNat (n N p i r : ℕ) : ℕ :=
  ((p-1)^r * n.choose r * i.choose r * (N.choose r)^(p-2)) % p

def coeffs (n N p i : ℕ) := (List.range (n+1)).map (coeffNat n N p i)

theorem poly_range (p n : ℕ) (f : ℕ → ℕ) :
    poly p ((List.range n).map f) =
      ∑ r ∈ range n, C (↑(f r) : ZMod p) * X ^ (n-1-r) := by
  induction n generalizing f with
  | zero => simp [poly]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,poly,List.map_map,ih,
      sum_range_succ',add_comm]
    simp only [List.length_map,List.length_range,Function.comp_apply,
      Nat.add_sub_cancel,Nat.sub_zero,Nat.sub_sub]
    apply congrArg (· + _)
    refine sum_congr rfl fun i hi ↦ ?_
    rw [add_comm 1 i]

def target (n N p i : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ range (n+1), C ((-1 : ZMod p)^r * (n.choose r : ZMod p) *
      (i.choose r : ZMod p) * (N.choose r : ZMod p)^(p-2)) * X^(n-r)

theorem target_eq (n N p i : ℕ) [Fact p.Prime] :
    target n N p i = poly p (coeffs n N p i) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one,zero_sub]
  simp only [target,coeffs,poly_range,coeffNat,cast_reduce,Nat.cast_mul,
    Nat.cast_pow,h,Nat.add_sub_cancel]

def directTest (r p : ℕ) : Bool :=
  let n := r/2
  let N := (p-1)/2-r%2
  trial p && decide (3 < p ∧ 2*n+2*(r%2)-1 < p) &&
    allLt (fun i =>
      (decide (i ≤ N) && obstruction n (N-n) p i) ||
      reject p (n+1) (coeffs n N p i)) p

def Direct (r p : ℕ) : Prop :=
  let n := r/2
  let N := (p-1)/2-r%2
  p.Prime ∧ 3 < p ∧ 2*n+2*(r%2)-1 < p ∧
    ∀ i, i < p → ¬ (target n N p i).Splits ∨ Witness n (N-n) p i

theorem direct_ok {r p : ℕ} (h : directTest r p = true) : Direct r p := by
  simp only [directTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp := trial_ok h.1.1
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp,h.1.2.1,h.1.2.2,?_⟩
  intro i hi
  have b := allLt_ok h.2 hi
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at b
  rcases b with z|z
  · exact Or.inr (obstruction_ok (by omega) z.2)
  · rw [target_eq]
    exact Or.inl (reject_ok z)


set_option maxHeartbeats 3500000 in
theorem direct11 : Direct 11 19 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct12 : Direct 12 29 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct13 : Direct 13 23 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct14 : Direct 14 23 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct15 : Direct 15 53 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct16 : Direct 16 23 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct21 : Direct 21 29 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct22 : Direct 22 29 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct23 : Direct 23 29 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct25 : Direct 25 43 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct27 : Direct 27 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct28 : Direct 28 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct29 : Direct 29 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct30 : Direct 30 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct31 : Direct 31 37 := direct_ok (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem direct32 : Direct 32 41 := direct_ok (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem complete (r : ℕ) (hr : 11 ≤ r) :
    (∃ p, Good r p) ∨ (∃ p, Direct r p) := by
  rcases le_or_gt 26738688 r with h|h
  · exact Or.inl (large r h)
  rcases le_or_gt 23703612 r with h₁|h₁
  · exact Or.inl (segment0 h₁ (by omega))
  rcases le_or_gt 21013016 r with h₁|h₁
  · exact Or.inl (segment1 h₁ (by omega))
  rcases le_or_gt 18627833 r with h₁|h₁
  · exact Or.inl (segment2 h₁ (by omega))
  rcases le_or_gt 16120285 r with h₁|h₁
  · exact Or.inl (segment3 h₁ (by omega))
  rcases le_or_gt 13950260 r with h₁|h₁
  · exact Or.inl (segment4 h₁ (by omega))
  rcases le_or_gt 11784900 r with h₁|h₁
  · exact Or.inl (segment5 h₁ (by omega))
  rcases le_or_gt 9955718 r with h₁|h₁
  · exact Or.inl (segment6 h₁ (by omega))
  rcases le_or_gt 8210210 r with h₁|h₁
  · exact Or.inl (segment7 h₁ (by omega))
  rcases le_or_gt 6609597 r with h₁|h₁
  · exact Or.inl (segment8 h₁ (by omega))
  rcases le_or_gt 5321119 r with h₁|h₁
  · exact Or.inl (segment9 h₁ (by omega))
  rcases le_or_gt 4082251 r with h₁|h₁
  · exact Or.inl (segment10 h₁ (by omega))
  rcases le_or_gt 3057265 r with h₁|h₁
  · exact Or.inl (segment11 h₁ (by omega))
  rcases le_or_gt 2182007 r with h₁|h₁
  · exact Or.inl (segment12 h₁ (by omega))
  rcases le_or_gt 1448800 r with h₁|h₁
  · exact Or.inl (segment13 h₁ (by omega))
  rcases le_or_gt 873697 r with h₁|h₁
  · exact Or.inl (segment14 h₁ (by omega))
  rcases le_or_gt 445231 r with h₁|h₁
  · exact Or.inl (segment15 h₁ (by omega))
  rcases le_or_gt 162126 r with h₁|h₁
  · exact Or.inl (segment16 h₁ (by omega))
  rcases le_or_gt 32631 r with h₁|h₁
  · exact Or.inl (segment17 h₁ (by omega))
  rcases le_or_gt 6846 r with h₁|h₁
  · exact Or.inl (segment18 h₁ (by omega))
  rcases le_or_gt 1668 r with h₁|h₁
  · exact Or.inl (segment19 h₁ (by omega))
  rcases le_or_gt 616 r with h₁|h₁
  · exact Or.inl (segment20 h₁ (by omega))
  rcases le_or_gt 364 r with h₁|h₁
  · exact Or.inl (segment21 h₁ (by omega))
  rcases le_or_gt 253 r with h₁|h₁
  · exact Or.inl (segment22 h₁ (by omega))
  rcases le_or_gt 177 r with h₁|h₁
  · exact Or.inl (segment23 h₁ (by omega))
  rcases le_or_gt 110 r with h₁|h₁
  · exact Or.inl (segment24 h₁ (by omega))
  rcases le_or_gt 43 r with h₁|h₁
  · exact Or.inl (segment25 h₁ (by omega))
  rcases le_or_gt 33 r with h₁|h₁
  · exact Or.inl (segment26 h₁ (by omega))
  interval_cases r
  · exact Or.inr ⟨19,direct11⟩
  · exact Or.inr ⟨29,direct12⟩
  · exact Or.inr ⟨23,direct13⟩
  · exact Or.inr ⟨23,direct14⟩
  · exact Or.inr ⟨53,direct15⟩
  · exact Or.inr ⟨23,direct16⟩
  · exact Or.inl (segment29 (by decide) (by decide))
  · exact Or.inl (segment29 (by decide) (by decide))
  · exact Or.inl (segment29 (by decide) (by decide))
  · exact Or.inl (segment29 (by decide) (by decide))
  · exact Or.inr ⟨29,direct21⟩
  · exact Or.inr ⟨29,direct22⟩
  · exact Or.inr ⟨29,direct23⟩
  · exact Or.inl (segment28 (by decide) (by decide))
  · exact Or.inr ⟨43,direct25⟩
  · exact Or.inl (segment27 (by decide) (by decide))
  · exact Or.inr ⟨41,direct27⟩
  · exact Or.inr ⟨41,direct28⟩
  · exact Or.inr ⟨41,direct29⟩
  · exact Or.inr ⟨41,direct30⟩
  · exact Or.inr ⟨37,direct31⟩
  · exact Or.inr ⟨41,direct32⟩

end

end StiffOrder

theorem OMA.solution : OMA.R_arxiv_2504_17184_R1.H3 := by
  intro r hr n
  rcases StiffOrder.complete r hr with ⟨p,h⟩ | ⟨p,h⟩
  · exact ⟨p,h.1,h.2.1,h.2.2.1,Or.inl h.2.2.2⟩
  · exact ⟨p,h.1,h.2.1,h.2.2.1,Or.inr h.2.2.2⟩
