import OMAReductions.R_oeis_a182750_R2

-- Credit: @longvvy

/-!
Prime windows at the scale 50^(p²) ≤ 4r².

For p ≤ 31, use elementary Chebyshev estimates and a finite certificate
of inequalities between factorial ratios. For p ≥ 37, integrate a signed
Gaussian weight whose positive part is confined to the target interval.
When log r ≥ 291600, a local disk estimate suffices. For the remaining
range we exploit the symmetry of the completed zeta function to obtain
two stronger zero exclusions at bounded heights.
-/

section

open Real Chebyshev Finset
open scoped ArithmeticFunction

namespace PrimeWindow

theorem scale {p r : ℕ} (hp : 5 ≤ p) (hr : r.Prime) (hs : 50^(p^2) ≤ 4*r^2) :
    1.92 * (p:ℝ)^2 ≤ log r := by
  have h : (50:ℝ)^(p^2) ≤ 4*(r:ℝ)^2 := by exact_mod_cast hs
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have h' := log_le_log (by positivity) h
  rw [log_pow, log_mul (by norm_num) (by positivity), log_pow,
    show (50:ℝ) = 2 * 5^2 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, show (4:ℝ) = 2^2 by norm_num, log_pow] at h'
  push_cast at h'
  have h25 : (25:ℝ) ≤ (p:ℝ)^2 := by
    exact_mod_cast (show 25 ≤ p^2 by nlinarith)
  have h50 : 3.91 ≤ log 2 + 2 * log 5 := by linarith [log_two_gt_d9, log_five_gt_d9]
  linarith only [h', h25, log_two_lt_d9, mul_le_mul_of_nonneg_left h50 (sq_nonneg (p:ℝ))]

theorem small_error {x : ℝ} (hx : 0 < x) (hl : 48 ≤ log x) :
    2000 * √x * log x * log x < x := by
  have hb : 2.7 ^ 20 ≤ exp 20 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 20
    simpa only [exp_one_pow, Nat.cast_ofNat] using h
  have hm : 2000 * (log x)^2 < √x := by
    rw [← exp_log hx, log_exp, ← exp_half]
    have hs : log x / 24 ≤ exp (log x / 4 - 10) := by
      linarith [add_one_le_exp (log x / 4 - 10)]
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ log x / 24) hs 2
    have hmul := mul_le_mul hb hsq (sq_nonneg _) (exp_pos _).le
    rw [← exp_nat_mul, ← exp_add] at hmul
    norm_num at hmul
    rw [show 20 + 2 * (log x / 4 - 10) = log x / 2 by ring] at hmul
    nlinarith
  nlinarith only [mul_lt_mul_of_pos_left hm (sqrt_pos.2 hx), sq_sqrt hx.le]

theorem prime_of_theta {r : ℕ} {y : ℝ} (hy : 0 < y) (hlt : θ r < θ y) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ (q:ℝ) ≤ y := by
  by_contra! hn
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE] at hlt
  apply hlt.not_ge
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt fun h =>
      (hn q hpr h).not_ge ((Nat.le_floor_iff hy.le).mp hle), hpr⟩
  · exact fun i _ _ => log_natCast_nonneg i

theorem prime_of_gain {r : ℕ} {y : ℝ} (hy : 0 < y) (hl : 48 ≤ log y)
    (hg : y ≤ 1000 * (ψ y - ψ r) * log y) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ (q:ℝ) ≤ y := by
  have hy1 : 1 ≤ y := by linarith [log_le_sub_one_of_pos hy]
  have hlt : θ r < θ y := by
    by_contra! hn
    have h : ψ y - ψ r ≤ 2 * √y * log y := by
      linarith [theta_le_psi r, psi_sub_theta_le hy1]
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ log y by linarith), small_error hy hl]
  exact prime_of_theta hy hlt

noncomputable def top (p r : ℕ) : ℝ :=
  (1 + 2.3 / ((p:ℝ) - 1)) * r

theorem top_spec {p r : ℕ} (hp : 5 ≤ p) :
    (r:ℝ) ≤ top p r ∧ (p:ℝ) * (top p r - r) = top p r + 1.3 * r := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : 0 < (p:ℝ) - 1 := by linarith
  unfold top
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 2.3 / ((p:ℝ)-1) by positivity)
      (show (0:ℝ) ≤ r by positivity)]
  · field_simp
    ring

theorem finish {p r : ℕ} (hp : 5 ≤ p) (hr : r.Prime)
    (hl : 48 ≤ log r)
    (hg : top p r ≤ 1000 * (ψ (top p r) - ψ r) * log (top p r)) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have ⟨hy, he⟩ := top_spec (r := r) hp
  obtain ⟨q,hq,hlo,hhi⟩ := prime_of_gain (hr0.trans_le hy)
    (hl.trans (log_le_log hr0 hy)) hg
  refine ⟨q,hq,hlo,?_⟩
  have h : 10 * ((p:ℝ) - 1) * q ≤ (10 * ((p:ℝ) - 1) + 23) * r := by
    linarith only [he, mul_le_mul_of_nonneg_left hhi (show 0 ≤ (p:ℝ)-1 by linarith)]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ p)] at h
  exact_mod_cast h

noncomputable def lf (x : ℝ) := Real.log (⌊x⌋₊.factorial : ℝ)

theorem fact_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ i ∈ Ioc 0 n, log (i:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_ne_zero n)), ih, sum_Ioc_succ_top (by omega), add_comm]

theorem factorial_sum {n N : ℕ} (hn : n ≤ N) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 N, Λ d * (↑(n / d) : ℝ) := by
  rw [fact_sum]
  calc
    _ = ∑ i ∈ Ioc 0 n, ∑ d ∈ Ioc 0 N, if d ∣ i then Λ d else 0 := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi0,hin⟩ := mem_Ioc.mp hi
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      have he : i.divisors = (Ioc 0 N).filter (fun d => d ∣ i) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hi0,
          (Nat.le_of_dvd hi0 h.1).trans (hin.trans hn)⟩, h.1⟩, fun h => ⟨h.2,hi0.ne'⟩⟩
      rw [he]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

/-- A linear combination of log factorials. Its contribution from any
prime power is either zero or its von Mangoldt weight. -/
noncomputable def ratio (x : ℝ) : ℝ :=
  lf x - lf (x/2) - lf (x/3) - lf (x/5) + lf (x/30)

noncomputable def wt (n : ℕ) : ℝ :=
  (n:ℝ) - ↑((n/2):ℕ) - ↑((n/3):ℕ) - ↑((n/5):ℕ) + ↑((n/30):ℕ)

theorem wt_bounds (n : ℕ) : 0 ≤ wt n ∧ wt n ≤ 1 := by
  let k := n % 30
  have hk : k < 30 := Nat.mod_lt _ (by decide)
  have h (d : ℕ) (hd : d ∣ 30) (hd0 : 0 < d) : n / d = (30/d)*(n/30) + k/d := by
    conv => lhs; arg 1; rw [← Nat.div_add_mod n 30]
    rw [← show d * (30/d) = 30 from Nat.mul_div_cancel' hd, mul_assoc,
      Nat.mul_add_div hd0, Nat.mul_div_cancel' hd]
  have h0 : wt n = wt k := by
    have he : (n:ℝ) = 30 * ↑((n/30):ℕ) + k := by exact_mod_cast (Nat.div_add_mod n 30).symm
    unfold wt
    rw [h 2 (by decide) (by decide), h 3 (by decide) (by decide), h 5 (by decide) (by decide),
      Nat.div_eq_of_lt hk, he]
    norm_num
    ring
  rw [h0]
  unfold wt
  interval_cases k <;> norm_num

theorem wt_one {n : ℕ} (hn : 0 < n) (hn' : n < 6) : wt n = 1 := by
  interval_cases n <;> norm_num [wt]

theorem ratio_sum (x : ℝ) :
    ratio x = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * wt (⌊x⌋₊ / d) := by
  let n := ⌊x⌋₊
  have e (k : ℕ) : lf (x / k) = ∑ d ∈ Ioc 0 n, Λ d * (↑(n / d / k) : ℝ) := by
    unfold lf
    rw [Nat.floor_div_natCast, factorial_sum (Nat.div_le_self n k)]
    refine sum_congr rfl fun d hd => ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d]
  have e2 := e 2
  have e3 := e 3
  have e5 := e 5
  have e30 := e 30
  norm_num only [Nat.cast_ofNat] at e2 e3 e5 e30
  have ex : lf x = ∑ d ∈ Ioc 0 n, Λ d * (↑(n / d) : ℝ) := factorial_sum le_rfl
  rw [ratio, ex, e2, e3, e5, e30, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  simp only [wt, mul_sub, mul_add, n]

theorem ratio_le (x : ℝ) : ratio x ≤ ψ x := by
  rw [ratio_sum, psi]
  exact sum_le_sum fun d _ => mul_le_of_le_one_right
    ArithmeticFunction.vonMangoldt_nonneg (wt_bounds _).2

theorem psi_ratio (x : ℝ) : ψ x ≤ ratio x + ψ (x/6) := by
  have he : ⌊x/6⌋₊ = ⌊x⌋₊ / 6 := by simpa using Nat.floor_div_natCast x 6
  have hf : Ioc 0 (⌊x⌋₊ / 6) = (Ioc 0 ⌊x⌋₊).filter (fun d => d ≤ ⌊x⌋₊ / 6) := by
    ext d
    simp only [mem_Ioc, mem_filter]
    have := Nat.div_le_self ⌊x⌋₊ 6
    omega
  rw [ratio_sum, psi, psi, he, hf, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd0,hdx⟩ := mem_Ioc.mp hd
  split_ifs with h
  · exact le_add_of_nonneg_left (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (wt_bounds _).1)
  · have h6 : ⌊x⌋₊ / d < 6 := by
      rw [Nat.div_lt_iff_lt_mul hd0, mul_comm]
      omega
    rw [wt_one (Nat.div_pos hdx hd0) h6, mul_one, add_zero]

theorem factorial_upper {n : ℕ} (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ n * log n - n + log n / 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : log (Stirling.stirlingSeq m.succ) ≤ log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.log_stirlingSeq_formula, Stirling.log_stirlingSeq_formula,
    log_mul (by norm_num) (by positivity), log_div (by positivity) (by positivity), log_exp,
    Nat.factorial_one, Nat.cast_one, log_one, mul_one, log_div (by norm_num) (by positivity),
    log_one, log_exp] at h
  linarith

theorem lf_err {x : ℝ} (hx : 1 ≤ x) :
    |lf x - (x * log x - x)| ≤ log x + 2 := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hn1 : (n:ℝ) ≤ x := Nat.floor_le hx0.le
  have hn2 : x < (n:ℝ) + 1 := Nat.lt_floor_add_one x
  have hl := log_le_log hn0 hn1
  have hl0 := log_natCast_nonneg n
  have hd : (n:ℝ) * (log x - log n) ≤ x - n := by
    have h := log_le_sub_one_of_pos (div_pos hx0 hn0)
    rw [log_div hx0.ne' hn0.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h hn0.le
    rw [mul_sub (n:ℝ) (x / n), mul_div_cancel₀ _ hn0.ne'] at hh
    linarith
  have hc : 0 ≤ log (2 * π) := log_nonneg (by linarith [pi_gt_three])
  change |log (n.factorial : ℝ) - _| ≤ _
  rw [abs_le]
  constructor
  · linarith [Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn), mul_le_mul_of_nonneg_right
      hn2.le (log_nonneg hx)]
  · linarith [factorial_upper hn, mul_le_mul_of_nonneg_left hl hn0.le,
      mul_le_mul_of_nonneg_right hn1 (log_nonneg hx)]

noncomputable def c : ℝ :=
  log 2 / 2 + log 3 / 3 + log 5 / 5 - (log 2 + log 3 + log 5) / 30

theorem c_bounds : 0.92129 ≤ c ∧ c ≤ 0.92130 := by
  unfold c
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_three_gt_d9,
    log_three_lt_d9, log_five_gt_d9, log_five_lt_d9]

theorem ratio_exact {x : ℝ} (hx : 30 ≤ x) :
    c * x - (5 * log x + 10) ≤ ratio x ∧
    ratio x ≤ c * x + (5 * log x + 10) := by
  have hx0 : 0 < x := by linarith
  have h (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ 30) :
      |lf (x/k) - (x/k * (log x - log k) - x/k)| ≤ log x + 2 := by
    have hk0 : 0 < k := by linarith
    rw [← log_div hx0.ne' hk0.ne']
    exact (lf_err (by rw [le_div_iff₀ hk0]; linarith)).trans
      (add_le_add_left (log_le_log (by positivity) (div_le_self hx0.le hk)) _)
  have h0 := abs_le.mp (lf_err (show 1 ≤ x by linarith))
  have h2 := abs_le.mp (h 2 (by norm_num) (by norm_num))
  have h3 := abs_le.mp (h 3 (by norm_num) (by norm_num))
  have h5 := abs_le.mp (h 5 (by norm_num) (by norm_num))
  have h30 := abs_le.mp (h 30 (by norm_num) (by norm_num))
  rw [show log 30 = log 2 + log 3 + log 5 by
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]
    norm_num] at h30
  rw [ratio,c]
  constructor <;> linarith

theorem ratio_estimate {x : ℝ} (hx : 30 ≤ x) :
    0.92129 * x - (5 * log x + 10) ≤ ratio x ∧
    ratio x ≤ 0.92130 * x + (5 * log x + 10) := by
  obtain ⟨h1,h2⟩ := ratio_exact hx
  have hx0 : 0 ≤ x := by linarith
  exact ⟨by linarith only [h1, mul_le_mul_of_nonneg_right c_bounds.1 hx0],
    by linarith only [h2, mul_le_mul_of_nonneg_right c_bounds.2 hx0]⟩

theorem size_aux {x : ℝ} (hx : 0 < x) (hl : 48 ≤ log x) :
    100000000 * log x ≤ x := by
  have hb : 2.7 ^ 30 ≤ exp 30 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 30
    simpa only [exp_one_pow, Nat.cast_ofNat] using h
  have hh := mul_le_mul hb (add_one_le_exp (log x - 30)) (by linarith) (exp_pos _).le
  rw [← exp_add, add_sub_cancel, exp_log hx] at hh
  linarith

theorem ratio_tight {x : ℝ} (hx : 0 < x) (hl : 48 ≤ log x)
    {y : ℝ} (hy : x ≤ 1000 * y) (hy' : y ≤ x) :
    0.921 * y ≤ ratio y ∧ ratio y ≤ 0.922 * y := by
  have hs := size_aux hx hl
  have h30 : 30 ≤ y := by linarith
  have h := ratio_estimate h30
  have := log_le_log (by linarith : 0 < y) hy'
  constructor <;> linarith

theorem psi_bounds {x : ℝ} (hx : 0 < x) (hl : 48 ≤ log x) :
    0.921 * x ≤ ψ x ∧ ψ x ≤ 1.12 * x := by
  have R := ratio_tight hx hl (y := x) (by linarith) le_rfl
  refine ⟨R.1.trans (ratio_le x), ?_⟩
  have R6 := ratio_tight hx hl (y := x/6) (by linarith) (by linarith)
  have R36 := ratio_tight hx hl (y := x/6/6) (by linarith) (by linarith)
  have R216 := ratio_tight hx hl (y := x/6/6/6) (by linarith) (by linarith)
  have U := psi_le_const_mul_self (show 0 ≤ x/6/6/6/6 by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at U
  push_cast at U
  linarith only [R.2, R6.2, R36.2, R216.2, U, hx,
    mul_lt_mul_of_pos_right log_two_lt_d9 hx,
    psi_ratio x, psi_ratio (x/6), psi_ratio (x/6/6), psi_ratio (x/6/6/6)]

theorem first_range {p r : ℕ} (hp : 5 ≤ p) (hp' : p ≤ 11) (hr : r.Prime)
    (hs : 50^(p^2) ≤ 4*r^2) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r := by
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h11 : (p:ℝ) ≤ 11 := by exact_mod_cast hp'
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hl : 48 ≤ log r := by nlinarith [scale hp hr hs]
  have ⟨hy, he⟩ := top_spec (r := r) hp
  have hly := hl.trans (log_le_log hr0 hy)
  have hy0 := hr0.trans_le hy
  have hu := (psi_bounds hr0 hl).2
  have hd := (psi_bounds hy0 hly).1
  have hgain : top p r ≤ 100 * (ψ (top p r) - ψ r) := by
    linarith only [hu, hd, hr0, he, mul_le_mul_of_nonneg_right h11 (sub_nonneg.mpr hy)]
  apply finish hp hr hl
  have hpos : 0 < ψ (top p r) - ψ r := by linarith
  linarith only [hgain, hy0, mul_le_mul_of_nonneg_left hly hpos.le]

/- A pair of tables specifies two nonnegative combinations of rescaled
factorial ratios. The coefficient on a prime power j depends only on
n = floor(x / j). A coefficient can change only at a multiple of k or k+1,
because each denominator is a multiple of one of these numbers. -/
def tick (n : Nat) : Nat := n + n/30 - (n/2 + n/3 + n/5)

abbrev Row := List (Nat × Nat)

def tab (n : Nat) (a : Row) : Nat :=
  List.rec 0 (fun z _ v => Nat.add (Nat.mul z.2 (tick (Nat.div n z.1))) v) a

def scan (a b : Row) (d l : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (tab (d * (l+i)) a ≤ tab (d * (l+i)) b) && scan a b d l i

def good (k T : ℕ) : Row → Bool
  | [] => true
  | (d,_) :: t => decide (k ≤ d ∧ d ≤ T ∧ (k ∣ d ∨ k+1 ∣ d)) && good k T t

def total : Row → ℕ
  | [] => 0
  | (_,m) :: t => m + total t

theorem tick_eq (n : ℕ) : (tick n : ℝ) = wt n := by
  have h := (wt_bounds n).1
  have h' : n/2 + n/3 + n/5 ≤ n + n/30 := by
    unfold wt at h
    exact_mod_cast (show ((n/2 : ℕ):ℝ) + ↑(n/3 : ℕ) + ↑(n/5 : ℕ) ≤
        (n:ℝ) + ↑(n/30 : ℕ) by linarith)
  rw [tick, Nat.cast_sub h', wt, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  ring

theorem tick_le (n : ℕ) : tick n ≤ 1 := by
  exact_mod_cast (show (tick n:ℝ) ≤ 1 by rw [tick_eq]; exact (wt_bounds n).2)

theorem tab_cons (n d m : ℕ) (t : Row) : tab n ((d,m)::t) = m * tick (n/d) + tab n t :=
  rfl

theorem tab_le (n : ℕ) (a : Row) : tab n a ≤ total a := by
  induction a with
  | nil => exact le_rfl
  | cons z t ih =>
    obtain ⟨d,m⟩ := z
    rw [tab_cons,total]
    exact Nat.add_le_add ((Nat.mul_le_mul_left m (tick_le (n/d))).trans (Nat.mul_one m).le) ih

theorem scan_ok {a b : Row} {d l w : ℕ} (hc : scan a b d l w = true)
    {j : ℕ} (hj : l ≤ j) (hj' : j < l + w) : tab (d*j) a ≤ tab (d*j) b := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases eq_or_ne j (l+w) with he | he
    · exact he ▸ hc.1
    · exact ih hc.2 (by omega)

theorem tab_eq {a : Row} {k T n m : ℕ} (ha : good k T a = true)
    (hmn : m ≤ n) (hm : k*(n/k) ≤ m) (hm' : (k+1)*(n/(k+1)) ≤ m) :
    tab n a = tab m a := by
  have aux (c d : ℕ) (h : c ∣ d) (hh : c*(n/c) ≤ m) : n/d = m/d := by
    obtain ⟨u,rfl⟩ := h
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    by_cases hc : c = 0
    · simp [hc]
    rw [show n / c = m / c from le_antisymm
      ((Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr (by rw [mul_comm]; exact hh))
      (Nat.div_le_div_right hmn)]
  induction a with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨d,v⟩ := z
    rw [good,Bool.and_eq_true,decide_eq_true_eq] at ha
    rw [tab_cons,tab_cons,ih ha.2]
    rcases ha.1.2.2 with h | h
    · rw [aux _ d h hm]
    · rw [aux _ d h hm']

theorem screen {a b : Row} {k T : ℕ} (hk : 0 < k)
    (ha : good k T a = true) (hb : good k T b = true)
    (hc : scan a b k 2 (T/k-1) = true) (hc' : scan a b (k+1) 1 (T/(k+1)) = true)
    {n : ℕ} (hn : k < n) (hn' : n < T) : tab n a ≤ tab n b := by
  let m := max (k*(n/k)) ((k+1)*(n/(k+1)))
  have hm : k*(n/k) ≤ m := le_max_left _ _
  have hm' : (k+1)*(n/(k+1)) ≤ m := le_max_right _ _
  have hmn : m ≤ n := max_le (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)
  have hi : 1 ≤ n/(k+1) := Nat.div_pos hn (by omega)
  rw [tab_eq ha hmn hm hm', tab_eq hb hmn hm hm']
  have hj := Nat.div_le_div_right (c := k) hn'.le
  have hj' := Nat.div_le_div_right (c := k+1) hn'.le
  rcases le_total (k*(n/k)) ((k+1)*(n/(k+1))) with h | h
  · unfold m
    rw [max_eq_right h]
    exact scan_ok hc' hi (by omega)
  · unfold m
    rw [max_eq_left h]
    apply scan_ok hc _ (by omega)
    by_contra! h'
    have hs := Nat.mul_le_mul_left k (show n/k ≤ 1 by omega)
    have ht := Nat.mul_le_mul_left (k+1) hi
    omega

noncomputable def blend (x : ℝ) : Row → ℝ
  | [] => 0
  | (d,m) :: t => m * ratio (x/d) + blend x t

theorem blend_sum (x : ℝ) (a : Row) :
    blend x a = ∑ j ∈ Ioc 0 ⌊x⌋₊, Λ j * tab (⌊x⌋₊/j) a := by
  induction a with
  | nil => simp [blend,tab]
  | cons z t ih =>
    obtain ⟨d,v⟩ := z
    have hd : ⌊x/d⌋₊ ≤ ⌊x⌋₊ := by rw [Nat.floor_div_natCast]; exact Nat.div_le_self _ _
    have he : ratio (x/d) = ∑ j ∈ Ioc 0 ⌊x⌋₊, Λ j * wt (⌊x/d⌋₊ / j) := by
      rw [ratio_sum]
      apply sum_subset
      · exact Ioc_subset_Ioc_right hd
      · intro j hj h
        have ht : ⌊x/d⌋₊ < j := by simp only [mem_Ioc] at hj h; omega
        simp [Nat.div_eq_of_lt ht,wt]
    rw [blend, he, ih, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [tab_cons, Nat.cast_add, Nat.cast_mul, tick_eq, Nat.floor_div_natCast,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d j]
    ring

theorem tab_zero {a : Row} {k T n : ℕ} (ha : good k T a = true) (hn : n < k) :
    tab n a = 0 := by
  induction a with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨d,v⟩ := z
    rw [good, Bool.and_eq_true, decide_eq_true_eq] at ha
    rw [tab_cons, ih ha.2, Nat.div_eq_of_lt (hn.trans_le ha.1.1)]
    simp [tick]

theorem psi_as_sum (x : ℝ) (d : ℕ) (hd : 0 < d) :
    ψ (x/d) = ∑ j ∈ Ioc 0 ⌊x⌋₊, if d ≤ ⌊x⌋₊ / j then Λ j else 0 := by
  rw [psi, Nat.floor_div_natCast, ← sum_filter]
  have he : Ioc 0 (⌊x⌋₊ / d) = (Ioc 0 ⌊x⌋₊).filter (fun j => d ≤ ⌊x⌋₊ / j) := by
    ext j
    simp only [mem_filter, mem_Ioc]
    by_cases hj : 0 < j
    · rw [Nat.le_div_iff_mul_le (by omega : 0 < d), Nat.le_div_iff_mul_le hj, mul_comm d j]
      have := Nat.le_mul_of_pos_right j (hd)
      omega
    · simp [hj]
  rw [he]

/-- The positive contribution can only come from n = k or from n ≥ T.
Those two pieces give the desired interval and the error at x / T. -/
theorem blend_upper {a b : Row} {k T : ℕ} (hk : 0 < k) (hT : k < T)
    (ha : good k T a = true) (hb : good k T b = true)
    (hc : scan a b k 2 (T/k-1) = true) (hc' : scan a b (k+1) 1 (T/(k+1)) = true)
    (x : ℝ) :
    blend x a - blend x b ≤
      total a * (ψ (x/k) - ψ (x/(↑(k+1 : ℕ))) + ψ (x/T)) := by
  rw [blend_sum, blend_sum, psi_as_sum x k hk, psi_as_sum x (k+1) (by omega), psi_as_sum x T (by omega), ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro j hj
  let n := ⌊x⌋₊/j
  have hp : 0 ≤ Λ j := ArithmeticFunction.vonMangoldt_nonneg
  have hq := mul_le_mul_of_nonneg_left (show (tab n a:ℝ) ≤ total a by
    exact_mod_cast tab_le n a) hp
  have hz : 0 ≤ Λ j * tab n b := by positivity
  change Λ j * tab n a - Λ j * tab n b ≤ (total a:ℝ) * ((if k ≤ n then Λ j else 0) -
    (if k+1 ≤ n then Λ j else 0) + (if T ≤ n then Λ j else 0))
  by_cases h : n < k
  · rw [tab_zero ha h, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]
    linarith
  by_cases h' : n < k+1
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    linarith
  by_cases h'' : n < T
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
    have he : (tab n a:ℝ) ≤ tab n b := by
      exact_mod_cast screen hk ha hb hc hc' (show k < n by omega) h''
    linarith only [mul_le_mul_of_nonneg_left he hp]
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    linarith

def score : Row → ℚ
  | [] => 0
  | (d,m) :: t => (m:ℚ) / d + score t

/-- Even allowing a cutoff as large as 2^(p^2), the error from powers of primes
is much smaller than the scale x/T. -/
theorem high {p T : ℕ} {x : ℝ} (hp : 13 ≤ p) (ht : 0 < T) (hT : T ≤ 2^(p^2))
    (hx : 0 < x) (hl : 1.92 * (p:ℝ)^2 ≤ log x) :
    10000 * T * log x ≤ √x ∧ 48 ≤ log (x/T) ∧ 10000 * log x ≤ x/T := by
  have hp' : (13:ℝ) ≤ p := by exact_mod_cast hp
  have h300 : 300 ≤ log x := by nlinarith
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hlog : log T ≤ 0.7 * (p:ℝ)^2 := by
    have h := log_le_log ht' (show (T:ℝ) ≤ 2^(p^2) by exact_mod_cast hT)
    rw [log_pow] at h
    push_cast at h
    have hu : log 2 ≤ 0.7 := by linarith [log_two_lt_d9]
    linarith only [h, mul_le_mul_of_nonneg_left hu (sq_nonneg (p:ℝ))]
  have hb : 2.7 ^ 12 ≤ exp 12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 12
    simpa only [exp_one_pow, Nat.cast_ofNat] using h
  have hm : 0.08 * log x ≤ exp (log x / 2 - log T - 12) := by
    linarith [add_one_le_exp (log x / 2 - log T - 12)]
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul hb hm (by linarith) (exp_pos _).le) ht'.le
  conv_rhs at hu =>
    arg 2
    rw [← exp_log ht']
  rw [← exp_add, ← exp_add,
    show 12 + (log x / 2 - log T - 12) + log T = log x / 2 by ring,
    exp_half, exp_log hx] at hu
  have he : 10000 * T * log x ≤ √x := by
    linarith only [hu, mul_pos ht' (show 0 < log x by linarith)]
  refine ⟨he,?_,?_⟩
  · rw [log_div hx.ne' ht'.ne']
    linarith
  · rw [le_div_iff₀ ht']
    have h1 : 1 ≤ x := by linarith [log_le_sub_one_of_pos hx]
    have h2 : √x ≤ x := by nlinarith [sq_sqrt hx.le]
    linarith

theorem blend_approx {x : ℝ} {k T : ℕ} {a : Row}
    (hk : 0 < k) (hx : 0 < x) (hx' : 300 ≤ log x) (hl : 10000 * log x ≤ x/T)
    (ha : good k T a = true) :
    c * x * (score a:ℝ) - 0.001 * total a * (x/T) ≤ blend x a ∧
    blend x a ≤ c * x * (score a:ℝ) + 0.001 * total a * (x/T) := by
  induction a with
  | nil => simp [score,blend,total]
  | cons z t ih =>
    obtain ⟨d,m⟩ := z
    rw [good, Bool.and_eq_true, decide_eq_true_eq] at ha
    have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from hk.trans_le ha.1.1)
    have hdT : (d:ℝ) ≤ T := by exact_mod_cast ha.1.2.1
    have hd' : 0 < (d:ℝ) := by linarith
    have hxy := div_le_div_of_nonneg_left hx.le hd' hdT
    have hly := log_le_log (div_pos hx hd') (div_le_self hx.le hd)
    have hr := ratio_exact (show 30 ≤ x/d by linarith)
    have hu : 5 * log (x/d) + 10 ≤ 0.001 * (x/T) := by linarith
    have h1 : c * (x/d) - 0.001 * (x/T) ≤ ratio (x/d) := by linarith
    have h2 : ratio (x/d) ≤ c * (x/d) + 0.001 * (x/T) := by linarith
    have h3 := ih ha.2
    rw [blend, score,total]
    push_cast
    simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
    constructor
    · linarith only [h3.1, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)]
    · linarith only [h3.2, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m)]

/-- A lower bound for the main term in terms of the total positive weight.
The constant 5/4 leaves enough for the tail, the factorial errors and higher powers. -/
def surplus (a b : Row) (T : ℕ) : Prop :=
  5 * (total a:ℚ) ≤ 4 * T * (score a - score b)

theorem cert_gain {a b : Row} {k T p : ℕ} (hp : 13 ≤ p) (hk : 0 < k)
    (hT : k < T) (hmax : T ≤ 2^(p^2))
    (ha : good k T a = true) (hb : good k T b = true) (hm : 0 < total a)
    (hm' : total b ≤ 5 * total a)
    (hc : scan a b k 2 (T/k-1) = true) (hc' : scan a b (k+1) 1 (T/(k+1)) = true)
    (hg : surplus a b T) {x : ℝ} (hx : 0 < x) (hl : 1.92 * (p:ℝ)^2 ≤ log x) :
    x/T ≤ 100 * (ψ (x/k) - ψ (x/↑(k+1:ℕ))) := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast hk.trans hT
  have h13 : (13:ℝ) ≤ p := by exact_mod_cast hp
  have h300 : 300 ≤ log x := by nlinarith
  obtain ⟨_,hl',he⟩ := high hp (hk.trans hT) hmax hx hl
  have hu := blend_upper hk hT ha hb hc hc' x
  have h1 := (blend_approx hk hx h300 he ha).1
  have h2 := (blend_approx hk hx h300 he hb).2
  have ht' := div_pos hx ht
  have h3 := (psi_bounds ht' hl').2
  have hp' : 0 < (total a:ℝ) := by exact_mod_cast hm
  have hq : (total b:ℝ) ≤ 5 * total a := by exact_mod_cast hm'
  unfold surplus at hg
  have hg' := Rat.cast_le (K := ℝ) |>.mpr hg
  push_cast at hg'
  have hc0 : 0 < c := by linarith [c_bounds.1]
  have hh := mul_le_mul_of_nonneg_left hg' (mul_pos hc0 ht').le
  have h4 : 5 * c * (x/T) * total a ≤
      4 * c * x * ((score a:ℝ) - score b) := by
    calc
      _ = c * (x/T) * (5 * total a) := by ring
      _ ≤ _ := hh
      _ = _ := by field_simp
  apply le_of_mul_le_mul_left _ hp'
  linarith only [hu,h1,h2,mul_le_mul_of_nonneg_left h3 hp'.le,h4,
    mul_le_mul_of_nonneg_right hq ht'.le,
    mul_le_mul_of_nonneg_right c_bounds.1 (mul_pos ht' hp').le, mul_pos ht' hp']

/-- A certificate uses only two finite lists and decidable arithmetic. -/
def Certified (p : ℕ) : Prop :=
  ∃ (k T : ℕ) (a b : Row), 0 < k ∧ k < T ∧ T ≤ 2^(p^2) ∧ 10*(p-1) ≤ 23*k ∧
    good k T a = true ∧ good k T b = true ∧ 0 < total a ∧ total b ≤ 5 * total a ∧
    scan a b k 2 (T/k-1) = true ∧ scan a b (k+1) 1 (T/(k+1)) = true ∧ surplus a b T

theorem of_certificate {p r : ℕ} (hp : 13 ≤ p) (hr : r.Prime)
    (hs : 50^(p^2) ≤ 4*r^2) (cert : Certified p) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r := by
  obtain ⟨k,T,a,b,hk,hT,hmax,hwidth,ha,hb,hm,hm',hc,hc',hg⟩ := cert
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have ht : 0 < (T:ℝ) := by exact_mod_cast hk.trans hT
  let x := (↑(k+1:ℕ):ℝ) * r
  let y := x / k
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := div_pos hx hk0
  have hyx : y ≤ x := div_le_self hx.le hkr
  have hrx : (r:ℝ) ≤ y := by
    rw [show y = x/k from rfl, le_div_iff₀ hk0]
    unfold x
    push_cast
    nlinarith
  have hly := (scale (by omega : 5 ≤ p) hr hs).trans (log_le_log hr0 hrx)
  have hlx := hly.trans (log_le_log hy hyx)
  have he := cert_gain hp hk hT hmax ha hb hm hm' hc hc' hg hx hlx
  have hex : x/↑(k+1:ℕ) = (r:ℝ) := mul_div_cancel_left₀ _ (by positivity)
  rw [hex] at he
  have hlt : θ r < θ y := by
    have htiny : 10000 * √y * log y ≤ x/T := by
      rw [le_div_iff₀ ht]
      have h := (high hp (hk.trans hT) hmax hy hly).1
      linarith only [mul_le_mul_of_nonneg_left h (sqrt_nonneg y), sq_sqrt hy.le,hyx]
    have hy1 : 1 ≤ y := le_trans (by exact_mod_cast hr.one_le) hrx
    change x/T ≤ 100 * (ψ y - ψ r) at he
    linarith only [htiny, theta_le_psi r, psi_sub_theta_le hy1,he,div_pos hx ht]
  obtain ⟨q,hq,hlo,hhi⟩ := prime_of_theta hy hlt
  have hn : k*q ≤ (k+1)*r := by
    unfold y x at hhi
    rw [le_div_iff₀ hk0, mul_comm] at hhi
    exact_mod_cast hhi
  refine ⟨q,hq,hlo,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hk
  linarith only [Nat.mul_le_mul_left (10*(p-1)) hn, Nat.mul_le_mul_right r hwidth]

end PrimeWindow

end

section

namespace PrimeWindow.Wide
def quick (n : ℕ) : ℕ := Nat.land (Nat.shiftRight 545942462 (n % 30)) 1

lemma quick_eq (n : ℕ) : quick n = tick n := by
  have hh : tick n = tick (n%30) := by
    have hk : n%30 < 30 := Nat.mod_lt _ (by decide)
    have hd (d : ℕ) (h : d ∣ 30) (hp : 0 < d) : n/d = (30/d)*(n/30)+(n%30)/d := by
      conv => lhs; arg 1; rw [← Nat.div_add_mod n 30]
      rw [← show d * (30/d) = 30 from Nat.mul_div_cancel' h, mul_assoc,
        Nat.mul_add_div hp, Nat.mul_div_cancel' h]
    rw [tick,tick,hd 2 (by decide) (by decide),hd 3 (by decide) (by decide),
      hd 5 (by decide) (by decide), Nat.div_eq_of_lt hk]
    norm_num
    omega
  rw [hh,quick]
  have hq : n%30 < 30 := Nat.mod_lt _ (by decide)
  generalize n%30 = j at *
  interval_cases j <;> decide

def fast (n : ℕ) (a : Row) : ℕ :=
  List.rec 0 (fun z _ v => Nat.add (Nat.mul z.2 (quick (Nat.div n z.1))) v) a

lemma fast_eq (n : ℕ) (a : Row) : fast n a = tab n a := by
  simp only [fast,tab,quick_eq]

lemma cat {a b : Row} {d l u v : ℕ} (h : scan a b d l u = true)
    (h' : scan a b d (l+u) v = true) : scan a b d l (u+v) = true := by
  induction v with
  | zero => exact h
  | succ v ih =>
    rw [scan,Bool.and_eq_true, Nat.add_assoc l] at h'
    rw [← Nat.add_assoc u v 1,scan,Bool.and_eq_true]
    exact ⟨h'.1,ih h'.2⟩

def a : Row := [(14, 1000000000), (84, 773724165), (105, 1000000000), (140, 951709513), (165, 1000000000),
  (168, 828540682), (195, 852081610), (196, 147918390), (210, 547973709), (255, 1458128014),
  (280, 1000000000), (285, 382167838), (336, 1000000000), (345, 469865443), (350, 172186765),
  (420, 732007587), (435, 840626207), (465, 606132438), (480, 393867562), (504, 584145923),
  (555, 1000000000), (560, 28072853), (615, 359565590), (616, 640434410), (630, 1060853632),
  (644, 712870534), (714, 606132438), (720, 873532023), (756, 505271732), (795, 617832162),
  (798, 768160850), (840, 1378218743), (915, 306545804), (1005, 1000000000), (1008,
  1602264848), (1050, 154959098), (1065, 541871986), (1078, 652613582), (1302, 180506351),
  (1316, 41272303), (1335, 111876497), (1380, 847783634), (1400, 134588142), (1414,
  671776096), (1456, 703654088), (1512, 1773724165), (1530, 280142666), (1545, 123382206),
  (1650, 1951709513), (1666, 1000000000), (1680, 972619017), (1862, 458128014), (1890,
  538149876), (1965, 1000000000), (1980, 446372845), (2002, 1000000000), (2160, 5777395086),
  (2175, 246092862), (2254, 1000000000), (2445, 827813235), (2475, 547973709), (2520,
  116943567), (2595, 1525108642), (2790, 379856603), (2800, 1493581499), (2842, 378068214),
  (2850, 127268455), (2865, 393867562), (2925, 274094136), (2970, 666122649), (3330,
  625805775), (3360, 277989887), (3374, 499297047), (3375, 639162348), (3514, 200519694),
  (3960, 862226321), (4018, 111185468), (4032, 64486510), (4522, 458128014), (4965, 73606867)]
def b : Row := [(15, 1000000000), (90, 773724165), (98, 1000000000), (150, 951709513), (154, 1000000000),
  (180, 828540682), (182, 1000000000), (224, 400055319), (225, 147918390), (238, 1000000000),
  (266, 458128014), (270, 1000000000), (300, 382167838), (322, 1000000000), (360, 642052209),
  (405, 70546392), (406, 929453608), (434, 732007587), (448, 160886902), (450, 679739305),
  (518, 296822227), (525, 929453608), (532, 357870088), (574, 111185468), (588, 690611550),
  (600, 1000000000), (602, 1000000000), (690, 479664461), (742, 1000000000), (750,
  1000000000), (784, 163699618), (810, 727565126), (826, 1000000000), (870, 641981726), (882,
  332198072), (885, 404038944), (900, 2), (924, 430499034), (938, 649770935), (980,
  951709513), (994, 226275835), (1022, 3), (1092, 773724165), (1134, 558939148), (1140,
  58471004), (1148, 312431996), (1155, 1124974370), (1275, 570359235), (1290, 190103621),
  (1358, 171459318), (1365, 57512057), (1442, 991842763), (1470, 329995922), (1498,
  921631875), (1500, 1951709513), (1620, 1580984841), (1764, 1479254429), (1770, 1632375),
  (1785, 109458745), (1800, 66677316), (1815, 951709513), (1834, 1000000000), (1848,
  828540682), (1946, 311874041), (1960, 48290487), (2044, 599944681), (2072, 358424560),
  (2086, 546413186), (2114, 38971936), (2142, 4882842400), (2145, 269539864), (2250, 4),
  (2268, 1008711699), (2282, 105383926), (2310, 738918299), (2415, 287994063), (2422,
  1000000000), (2430, 1070546392), (2436, 703177773), (2730, 547973709), (2786, 1000000000),
  (3195, 965040554), (3206, 267992413), (3220, 393867562), (3225, 296822227), (3255,
  510029902), (3262, 1000000000), (3315, 928041786), (3612, 6), (3705, 234249448), (3724,
  790048302), (3920, 14974145), (4452, 726225523), (4500, 1246260055), (4740, 1382472867),
  (4935, 839113098), (4950, 93984860), (5025, 679739305), (24010, 5), (28014, 5869898721),
  (42014, 1018724936), (84014, 1289262573)]
def k : ℕ := 14
def T : ℕ := 168000

set_option maxRecDepth 8000 in
def left (n : ℕ) :=
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 14))) (
    Nat.add (Nat.mul 773724165 (quick (Nat.div n 84))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 105))) (
    Nat.add (Nat.mul 951709513 (quick (Nat.div n 140))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 165))) (
    Nat.add (Nat.mul 828540682 (quick (Nat.div n 168))) (
    Nat.add (Nat.mul 852081610 (quick (Nat.div n 195))) (
    Nat.add (Nat.mul 147918390 (quick (Nat.div n 196))) (
    Nat.add (Nat.mul 547973709 (quick (Nat.div n 210))) (
    Nat.add (Nat.mul 1458128014 (quick (Nat.div n 255))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 280))) (
    Nat.add (Nat.mul 382167838 (quick (Nat.div n 285))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 336))) (
    Nat.add (Nat.mul 469865443 (quick (Nat.div n 345))) (
    Nat.add (Nat.mul 172186765 (quick (Nat.div n 350))) (
    Nat.add (Nat.mul 732007587 (quick (Nat.div n 420))) (
    Nat.add (Nat.mul 840626207 (quick (Nat.div n 435))) (
    Nat.add (Nat.mul 606132438 (quick (Nat.div n 465))) (
    Nat.add (Nat.mul 393867562 (quick (Nat.div n 480))) (
    Nat.add (Nat.mul 584145923 (quick (Nat.div n 504))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 555))) (
    Nat.add (Nat.mul 28072853 (quick (Nat.div n 560))) (
    Nat.add (Nat.mul 359565590 (quick (Nat.div n 615))) (
    Nat.add (Nat.mul 640434410 (quick (Nat.div n 616))) (
    Nat.add (Nat.mul 1060853632 (quick (Nat.div n 630))) (
    Nat.add (Nat.mul 712870534 (quick (Nat.div n 644))) (
    Nat.add (Nat.mul 606132438 (quick (Nat.div n 714))) (
    Nat.add (Nat.mul 873532023 (quick (Nat.div n 720))) (
    Nat.add (Nat.mul 505271732 (quick (Nat.div n 756))) (
    Nat.add (Nat.mul 617832162 (quick (Nat.div n 795))) (
    Nat.add (Nat.mul 768160850 (quick (Nat.div n 798))) (
    Nat.add (Nat.mul 1378218743 (quick (Nat.div n 840))) (
    Nat.add (Nat.mul 306545804 (quick (Nat.div n 915))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 1005))) (
    Nat.add (Nat.mul 1602264848 (quick (Nat.div n 1008))) (
    Nat.add (Nat.mul 154959098 (quick (Nat.div n 1050))) (
    Nat.add (Nat.mul 541871986 (quick (Nat.div n 1065))) (
    Nat.add (Nat.mul 652613582 (quick (Nat.div n 1078))) (
    Nat.add (Nat.mul 180506351 (quick (Nat.div n 1302))) (
    Nat.add (Nat.mul 41272303 (quick (Nat.div n 1316))) (
    Nat.add (Nat.mul 111876497 (quick (Nat.div n 1335))) (
    Nat.add (Nat.mul 847783634 (quick (Nat.div n 1380))) (
    Nat.add (Nat.mul 134588142 (quick (Nat.div n 1400))) (
    Nat.add (Nat.mul 671776096 (quick (Nat.div n 1414))) (
    Nat.add (Nat.mul 703654088 (quick (Nat.div n 1456))) (
    Nat.add (Nat.mul 1773724165 (quick (Nat.div n 1512))) (
    Nat.add (Nat.mul 280142666 (quick (Nat.div n 1530))) (
    Nat.add (Nat.mul 123382206 (quick (Nat.div n 1545))) (
    Nat.add (Nat.mul 1951709513 (quick (Nat.div n 1650))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 1666))) (
    Nat.add (Nat.mul 972619017 (quick (Nat.div n 1680))) (
    Nat.add (Nat.mul 458128014 (quick (Nat.div n 1862))) (
    Nat.add (Nat.mul 538149876 (quick (Nat.div n 1890))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 1965))) (
    Nat.add (Nat.mul 446372845 (quick (Nat.div n 1980))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 2002))) (
    Nat.add (Nat.mul 5777395086 (quick (Nat.div n 2160))) (
    Nat.add (Nat.mul 246092862 (quick (Nat.div n 2175))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 2254))) (
    Nat.add (Nat.mul 827813235 (quick (Nat.div n 2445))) (
    Nat.add (Nat.mul 547973709 (quick (Nat.div n 2475))) (
    Nat.add (Nat.mul 116943567 (quick (Nat.div n 2520))) (
    Nat.add (Nat.mul 1525108642 (quick (Nat.div n 2595))) (
    Nat.add (Nat.mul 379856603 (quick (Nat.div n 2790))) (
    Nat.add (Nat.mul 1493581499 (quick (Nat.div n 2800))) (
    Nat.add (Nat.mul 378068214 (quick (Nat.div n 2842))) (
    Nat.add (Nat.mul 127268455 (quick (Nat.div n 2850))) (
    Nat.add (Nat.mul 393867562 (quick (Nat.div n 2865))) (
    Nat.add (Nat.mul 274094136 (quick (Nat.div n 2925))) (
    Nat.add (Nat.mul 666122649 (quick (Nat.div n 2970))) (
    Nat.add (Nat.mul 625805775 (quick (Nat.div n 3330))) (
    Nat.add (Nat.mul 277989887 (quick (Nat.div n 3360))) (
    Nat.add (Nat.mul 499297047 (quick (Nat.div n 3374))) (
    Nat.add (Nat.mul 639162348 (quick (Nat.div n 3375))) (
    Nat.add (Nat.mul 200519694 (quick (Nat.div n 3514))) (
    Nat.add (Nat.mul 862226321 (quick (Nat.div n 3960))) (
    Nat.add (Nat.mul 111185468 (quick (Nat.div n 4018))) (
    Nat.add (Nat.mul 64486510 (quick (Nat.div n 4032))) (
    Nat.add (Nat.mul 458128014 (quick (Nat.div n 4522))) (
    Nat.add (Nat.mul 73606867 (quick (Nat.div n 4965))) (
    0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 8000 in
def right (n : ℕ) :=
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 15))) (
    Nat.add (Nat.mul 773724165 (quick (Nat.div n 90))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 98))) (
    Nat.add (Nat.mul 951709513 (quick (Nat.div n 150))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 154))) (
    Nat.add (Nat.mul 828540682 (quick (Nat.div n 180))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 182))) (
    Nat.add (Nat.mul 400055319 (quick (Nat.div n 224))) (
    Nat.add (Nat.mul 147918390 (quick (Nat.div n 225))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 238))) (
    Nat.add (Nat.mul 458128014 (quick (Nat.div n 266))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 270))) (
    Nat.add (Nat.mul 382167838 (quick (Nat.div n 300))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 322))) (
    Nat.add (Nat.mul 642052209 (quick (Nat.div n 360))) (
    Nat.add (Nat.mul 70546392 (quick (Nat.div n 405))) (
    Nat.add (Nat.mul 929453608 (quick (Nat.div n 406))) (
    Nat.add (Nat.mul 732007587 (quick (Nat.div n 434))) (
    Nat.add (Nat.mul 160886902 (quick (Nat.div n 448))) (
    Nat.add (Nat.mul 679739305 (quick (Nat.div n 450))) (
    Nat.add (Nat.mul 296822227 (quick (Nat.div n 518))) (
    Nat.add (Nat.mul 929453608 (quick (Nat.div n 525))) (
    Nat.add (Nat.mul 357870088 (quick (Nat.div n 532))) (
    Nat.add (Nat.mul 111185468 (quick (Nat.div n 574))) (
    Nat.add (Nat.mul 690611550 (quick (Nat.div n 588))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 600))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 602))) (
    Nat.add (Nat.mul 479664461 (quick (Nat.div n 690))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 742))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 750))) (
    Nat.add (Nat.mul 163699618 (quick (Nat.div n 784))) (
    Nat.add (Nat.mul 727565126 (quick (Nat.div n 810))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 826))) (
    Nat.add (Nat.mul 641981726 (quick (Nat.div n 870))) (
    Nat.add (Nat.mul 332198072 (quick (Nat.div n 882))) (
    Nat.add (Nat.mul 404038944 (quick (Nat.div n 885))) (
    Nat.add (Nat.mul 2 (quick (Nat.div n 900))) (
    Nat.add (Nat.mul 430499034 (quick (Nat.div n 924))) (
    Nat.add (Nat.mul 649770935 (quick (Nat.div n 938))) (
    Nat.add (Nat.mul 951709513 (quick (Nat.div n 980))) (
    Nat.add (Nat.mul 226275835 (quick (Nat.div n 994))) (
    Nat.add (Nat.mul 3 (quick (Nat.div n 1022))) (
    Nat.add (Nat.mul 773724165 (quick (Nat.div n 1092))) (
    Nat.add (Nat.mul 558939148 (quick (Nat.div n 1134))) (
    Nat.add (Nat.mul 58471004 (quick (Nat.div n 1140))) (
    Nat.add (Nat.mul 312431996 (quick (Nat.div n 1148))) (
    Nat.add (Nat.mul 1124974370 (quick (Nat.div n 1155))) (
    Nat.add (Nat.mul 570359235 (quick (Nat.div n 1275))) (
    Nat.add (Nat.mul 190103621 (quick (Nat.div n 1290))) (
    Nat.add (Nat.mul 171459318 (quick (Nat.div n 1358))) (
    Nat.add (Nat.mul 57512057 (quick (Nat.div n 1365))) (
    Nat.add (Nat.mul 991842763 (quick (Nat.div n 1442))) (
    Nat.add (Nat.mul 329995922 (quick (Nat.div n 1470))) (
    Nat.add (Nat.mul 921631875 (quick (Nat.div n 1498))) (
    Nat.add (Nat.mul 1951709513 (quick (Nat.div n 1500))) (
    Nat.add (Nat.mul 1580984841 (quick (Nat.div n 1620))) (
    Nat.add (Nat.mul 1479254429 (quick (Nat.div n 1764))) (
    Nat.add (Nat.mul 1632375 (quick (Nat.div n 1770))) (
    Nat.add (Nat.mul 109458745 (quick (Nat.div n 1785))) (
    Nat.add (Nat.mul 66677316 (quick (Nat.div n 1800))) (
    Nat.add (Nat.mul 951709513 (quick (Nat.div n 1815))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 1834))) (
    Nat.add (Nat.mul 828540682 (quick (Nat.div n 1848))) (
    Nat.add (Nat.mul 311874041 (quick (Nat.div n 1946))) (
    Nat.add (Nat.mul 48290487 (quick (Nat.div n 1960))) (
    Nat.add (Nat.mul 599944681 (quick (Nat.div n 2044))) (
    Nat.add (Nat.mul 358424560 (quick (Nat.div n 2072))) (
    Nat.add (Nat.mul 546413186 (quick (Nat.div n 2086))) (
    Nat.add (Nat.mul 38971936 (quick (Nat.div n 2114))) (
    Nat.add (Nat.mul 4882842400 (quick (Nat.div n 2142))) (
    Nat.add (Nat.mul 269539864 (quick (Nat.div n 2145))) (
    Nat.add (Nat.mul 4 (quick (Nat.div n 2250))) (
    Nat.add (Nat.mul 1008711699 (quick (Nat.div n 2268))) (
    Nat.add (Nat.mul 105383926 (quick (Nat.div n 2282))) (
    Nat.add (Nat.mul 738918299 (quick (Nat.div n 2310))) (
    Nat.add (Nat.mul 287994063 (quick (Nat.div n 2415))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 2422))) (
    Nat.add (Nat.mul 1070546392 (quick (Nat.div n 2430))) (
    Nat.add (Nat.mul 703177773 (quick (Nat.div n 2436))) (
    Nat.add (Nat.mul 547973709 (quick (Nat.div n 2730))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 2786))) (
    Nat.add (Nat.mul 965040554 (quick (Nat.div n 3195))) (
    Nat.add (Nat.mul 267992413 (quick (Nat.div n 3206))) (
    Nat.add (Nat.mul 393867562 (quick (Nat.div n 3220))) (
    Nat.add (Nat.mul 296822227 (quick (Nat.div n 3225))) (
    Nat.add (Nat.mul 510029902 (quick (Nat.div n 3255))) (
    Nat.add (Nat.mul 1000000000 (quick (Nat.div n 3262))) (
    Nat.add (Nat.mul 928041786 (quick (Nat.div n 3315))) (
    Nat.add (Nat.mul 6 (quick (Nat.div n 3612))) (
    Nat.add (Nat.mul 234249448 (quick (Nat.div n 3705))) (
    Nat.add (Nat.mul 790048302 (quick (Nat.div n 3724))) (
    Nat.add (Nat.mul 14974145 (quick (Nat.div n 3920))) (
    Nat.add (Nat.mul 726225523 (quick (Nat.div n 4452))) (
    Nat.add (Nat.mul 1246260055 (quick (Nat.div n 4500))) (
    Nat.add (Nat.mul 1382472867 (quick (Nat.div n 4740))) (
    Nat.add (Nat.mul 839113098 (quick (Nat.div n 4935))) (
    Nat.add (Nat.mul 93984860 (quick (Nat.div n 4950))) (
    Nat.add (Nat.mul 679739305 (quick (Nat.div n 5025))) (
    Nat.add (Nat.mul 5 (quick (Nat.div n 24010))) (
    Nat.add (Nat.mul 5869898721 (quick (Nat.div n 28014))) (
    Nat.add (Nat.mul 1018724936 (quick (Nat.div n 42014))) (
    Nat.add (Nat.mul 1289262573 (quick (Nat.div n 84014))) (
    0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def test (d l : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (left (d * (l+i)) ≤ right (d * (l+i))) && test d l i

set_option maxRecDepth 8000 in
lemma left_eq (n : ℕ) : left n = tab n a := by
  rw [← fast_eq]
  rfl

set_option maxRecDepth 8000 in
lemma right_eq (n : ℕ) : right n = tab n b := by
  rw [← fast_eq]
  rfl

lemma test_ok {d l w : ℕ} (h : test d l w = true) : scan a b d l w = true := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [test,Bool.and_eq_true,left_eq,right_eq] at h
    rw [scan,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

structure Valid (d l w : ℕ) : Prop where
  ok : scan a b d l w = true

theorem part {d l w : ℕ} (h : test d l w = true) : Valid d l w := ⟨test_ok h⟩

theorem combine {d l u v : ℕ} (h : Valid d l u) (h' : Valid d (l+u) v) :
    Valid d l (u+v) := ⟨cat h.ok h'.ok⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_0_box : { _u : Unit // test 14 2 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_0 : test 14 2 500 = true := piece14_0_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_500_box : { _u : Unit // test 14 502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_500 : test 14 502 500 = true := piece14_500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_1000_box : { _u : Unit // test 14 1002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_1000 : test 14 1002 500 = true := piece14_1000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_1500_box : { _u : Unit // test 14 1502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_1500 : test 14 1502 500 = true := piece14_1500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_2000_box : { _u : Unit // test 14 2002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_2000 : test 14 2002 500 = true := piece14_2000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_2500_box : { _u : Unit // test 14 2502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_2500 : test 14 2502 500 = true := piece14_2500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_3000_box : { _u : Unit // test 14 3002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_3000 : test 14 3002 500 = true := piece14_3000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_3500_box : { _u : Unit // test 14 3502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_3500 : test 14 3502 500 = true := piece14_3500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_4000_box : { _u : Unit // test 14 4002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_4000 : test 14 4002 500 = true := piece14_4000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_4500_box : { _u : Unit // test 14 4502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_4500 : test 14 4502 500 = true := piece14_4500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_5000_box : { _u : Unit // test 14 5002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_5000 : test 14 5002 500 = true := piece14_5000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_5500_box : { _u : Unit // test 14 5502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_5500 : test 14 5502 500 = true := piece14_5500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_6000_box : { _u : Unit // test 14 6002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_6000 : test 14 6002 500 = true := piece14_6000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_6500_box : { _u : Unit // test 14 6502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_6500 : test 14 6502 500 = true := piece14_6500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_7000_box : { _u : Unit // test 14 7002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_7000 : test 14 7002 500 = true := piece14_7000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_7500_box : { _u : Unit // test 14 7502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_7500 : test 14 7502 500 = true := piece14_7500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_8000_box : { _u : Unit // test 14 8002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_8000 : test 14 8002 500 = true := piece14_8000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_8500_box : { _u : Unit // test 14 8502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_8500 : test 14 8502 500 = true := piece14_8500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_9000_box : { _u : Unit // test 14 9002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_9000 : test 14 9002 500 = true := piece14_9000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_9500_box : { _u : Unit // test 14 9502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_9500 : test 14 9502 500 = true := piece14_9500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_10000_box : { _u : Unit // test 14 10002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_10000 : test 14 10002 500 = true := piece14_10000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_10500_box : { _u : Unit // test 14 10502 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_10500 : test 14 10502 500 = true := piece14_10500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_11000_box : { _u : Unit // test 14 11002 500 = true } := ⟨(), by decide +kernel⟩
theorem piece14_11000 : test 14 11002 500 = true := piece14_11000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece14_11500_box : { _u : Unit // test 14 11502 499 = true } := ⟨(), by decide +kernel⟩
theorem piece14_11500 : test 14 11502 499 = true := piece14_11500_box.2

set_option maxRecDepth 5000 in
theorem check0 : Valid 14 2 11999 :=
  (combine (d := 14) (l := 2) (u := 11500) (v := 499)
    (combine (d := 14) (l := 2) (u := 11000) (v := 500)
    (combine (d := 14) (l := 2) (u := 10500) (v := 500)
    (combine (d := 14) (l := 2) (u := 10000) (v := 500)
    (combine (d := 14) (l := 2) (u := 9500) (v := 500)
    (combine (d := 14) (l := 2) (u := 9000) (v := 500)
    (combine (d := 14) (l := 2) (u := 8500) (v := 500)
    (combine (d := 14) (l := 2) (u := 8000) (v := 500)
    (combine (d := 14) (l := 2) (u := 7500) (v := 500)
    (combine (d := 14) (l := 2) (u := 7000) (v := 500)
    (combine (d := 14) (l := 2) (u := 6500) (v := 500)
    (combine (d := 14) (l := 2) (u := 6000) (v := 500)
    (combine (d := 14) (l := 2) (u := 5500) (v := 500)
    (combine (d := 14) (l := 2) (u := 5000) (v := 500)
    (combine (d := 14) (l := 2) (u := 4500) (v := 500)
    (combine (d := 14) (l := 2) (u := 4000) (v := 500)
    (combine (d := 14) (l := 2) (u := 3500) (v := 500)
    (combine (d := 14) (l := 2) (u := 3000) (v := 500)
    (combine (d := 14) (l := 2) (u := 2500) (v := 500)
    (combine (d := 14) (l := 2) (u := 2000) (v := 500)
    (combine (d := 14) (l := 2) (u := 1500) (v := 500)
    (combine (d := 14) (l := 2) (u := 1000) (v := 500)
    (combine (d := 14) (l := 2) (u := 500) (v := 500)
    (part piece14_0) (part piece14_500)) (part piece14_1000)) (part piece14_1500)) (part piece14_2000)) (part piece14_2500)) (part piece14_3000)) (part piece14_3500)) (part piece14_4000)) (part piece14_4500)) (part piece14_5000)) (part piece14_5500)) (part piece14_6000)) (part piece14_6500)) (part piece14_7000)) (part piece14_7500)) (part piece14_8000)) (part piece14_8500)) (part piece14_9000)) (part piece14_9500)) (part piece14_10000)) (part piece14_10500)) (part piece14_11000)) (part piece14_11500))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_0_box : { _u : Unit // test 15 1 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_0 : test 15 1 500 = true := piece15_0_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_500_box : { _u : Unit // test 15 501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_500 : test 15 501 500 = true := piece15_500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_1000_box : { _u : Unit // test 15 1001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_1000 : test 15 1001 500 = true := piece15_1000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_1500_box : { _u : Unit // test 15 1501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_1500 : test 15 1501 500 = true := piece15_1500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_2000_box : { _u : Unit // test 15 2001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_2000 : test 15 2001 500 = true := piece15_2000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_2500_box : { _u : Unit // test 15 2501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_2500 : test 15 2501 500 = true := piece15_2500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_3000_box : { _u : Unit // test 15 3001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_3000 : test 15 3001 500 = true := piece15_3000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_3500_box : { _u : Unit // test 15 3501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_3500 : test 15 3501 500 = true := piece15_3500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_4000_box : { _u : Unit // test 15 4001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_4000 : test 15 4001 500 = true := piece15_4000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_4500_box : { _u : Unit // test 15 4501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_4500 : test 15 4501 500 = true := piece15_4500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_5000_box : { _u : Unit // test 15 5001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_5000 : test 15 5001 500 = true := piece15_5000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_5500_box : { _u : Unit // test 15 5501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_5500 : test 15 5501 500 = true := piece15_5500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_6000_box : { _u : Unit // test 15 6001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_6000 : test 15 6001 500 = true := piece15_6000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_6500_box : { _u : Unit // test 15 6501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_6500 : test 15 6501 500 = true := piece15_6500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_7000_box : { _u : Unit // test 15 7001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_7000 : test 15 7001 500 = true := piece15_7000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_7500_box : { _u : Unit // test 15 7501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_7500 : test 15 7501 500 = true := piece15_7500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_8000_box : { _u : Unit // test 15 8001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_8000 : test 15 8001 500 = true := piece15_8000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_8500_box : { _u : Unit // test 15 8501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_8500 : test 15 8501 500 = true := piece15_8500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_9000_box : { _u : Unit // test 15 9001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_9000 : test 15 9001 500 = true := piece15_9000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_9500_box : { _u : Unit // test 15 9501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_9500 : test 15 9501 500 = true := piece15_9500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_10000_box : { _u : Unit // test 15 10001 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_10000 : test 15 10001 500 = true := piece15_10000_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_10500_box : { _u : Unit // test 15 10501 500 = true } := ⟨(), by decide +kernel⟩
theorem piece15_10500 : test 15 10501 500 = true := piece15_10500_box.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private def piece15_11000_box : { _u : Unit // test 15 11001 200 = true } := ⟨(), by decide +kernel⟩
theorem piece15_11000 : test 15 11001 200 = true := piece15_11000_box.2

set_option maxRecDepth 5000 in
theorem check1 : Valid 15 1 11200 :=
  (combine (d := 15) (l := 1) (u := 11000) (v := 200)
    (combine (d := 15) (l := 1) (u := 10500) (v := 500)
    (combine (d := 15) (l := 1) (u := 10000) (v := 500)
    (combine (d := 15) (l := 1) (u := 9500) (v := 500)
    (combine (d := 15) (l := 1) (u := 9000) (v := 500)
    (combine (d := 15) (l := 1) (u := 8500) (v := 500)
    (combine (d := 15) (l := 1) (u := 8000) (v := 500)
    (combine (d := 15) (l := 1) (u := 7500) (v := 500)
    (combine (d := 15) (l := 1) (u := 7000) (v := 500)
    (combine (d := 15) (l := 1) (u := 6500) (v := 500)
    (combine (d := 15) (l := 1) (u := 6000) (v := 500)
    (combine (d := 15) (l := 1) (u := 5500) (v := 500)
    (combine (d := 15) (l := 1) (u := 5000) (v := 500)
    (combine (d := 15) (l := 1) (u := 4500) (v := 500)
    (combine (d := 15) (l := 1) (u := 4000) (v := 500)
    (combine (d := 15) (l := 1) (u := 3500) (v := 500)
    (combine (d := 15) (l := 1) (u := 3000) (v := 500)
    (combine (d := 15) (l := 1) (u := 2500) (v := 500)
    (combine (d := 15) (l := 1) (u := 2000) (v := 500)
    (combine (d := 15) (l := 1) (u := 1500) (v := 500)
    (combine (d := 15) (l := 1) (u := 1000) (v := 500)
    (combine (d := 15) (l := 1) (u := 500) (v := 500)
    (part piece15_0) (part piece15_500)) (part piece15_1000)) (part piece15_1500)) (part piece15_2000)) (part piece15_2500)) (part piece15_3000)) (part piece15_3500)) (part piece15_4000)) (part piece15_4500)) (part piece15_5000)) (part piece15_5500)) (part piece15_6000)) (part piece15_6500)) (part piece15_7000)) (part piece15_7500)) (part piece15_8000)) (part piece15_8500)) (part piece15_9000)) (part piece15_9500)) (part piece15_10000)) (part piece15_10500)) (part piece15_11000))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private def checked_box : { _u : Unit // surplus a b T } := ⟨(), by unfold surplus; decide +kernel⟩
theorem checked : surplus a b T := checked_box.2

set_option maxRecDepth 8000 in
theorem certificate {p : ℕ} (hp : 13 ≤ p) (hp' : p ≤ 33) : Certified p := by
  have ht : T ≤ 2^(p^2) :=
    (show T ≤ 2^18 by decide).trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hw : 10*(p-1) ≤ 23*k := by unfold k; omega
  refine ⟨k,T,a,b,by decide,by decide,ht,hw,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_,?_,checked⟩

  · rw [show T/k-1 = 11999 by decide,show k = 14 from rfl]
    exact check0.ok
  · rw [show T/(k+1) = 11200 by decide,show k+1 = 15 from rfl]
    exact check1.ok

end PrimeWindow.Wide

namespace PrimeWindow

theorem through_31 {p r : ℕ} (hpr : p.Prime) (hp : 5 ≤ p) (hp' : p ≤ 31)
    (hr : r.Prime) (hs : 50^(p^2) ≤ 4*r^2) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r := by
  by_cases h : p ≤ 11
  · exact first_range hp h hr hs
  have h13 : 13 ≤ p := by
    by_contra! h'
    have he : p = 12 := by omega
    exact (by decide : ¬ Nat.Prime 12) (he ▸ hpr)
  exact of_certificate h13 hr hs (Wide.certificate h13 (by omega))

end PrimeWindow

end

section

/-! Explicit analytic estimates for the zeta function.
The proof uses a disk argument, Mellin continuation of the fractional part
integral, and a nonnegative trigonometric polynomial of degree four. -/

open Complex Metric Filter Topology
open scoped ArithmeticFunction ComplexConjugate

namespace PrimeWindow.Disk

noncomputable section

/-- The sharp centre derivative bound for a map to a half plane. -/
theorem half_plane {g : ℂ → ℂ} {M r : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hg0 : g 0 = 0)
    (hb : ∀ z ∈ ball (0 : ℂ) r, (g z).re ≤ M) :
    ‖deriv g 0‖ ≤ 2 * M / r := by
  let w := fun z => (2 : ℂ) * M - g z
  have hw (z) (hz : z ∈ ball (0 : ℂ) r) : w z ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [w] at h'
    linarith [hb z hz]
  have hd : DifferentiableOn ℂ (g / w) (ball 0 r) := hg.div (hg.const_sub _) hw
  have ht : Set.MapsTo (g / w) (ball 0 r) (closedBall ((g / w) 0) 1) := by
    intro z hz
    have h : ‖g z‖ ≤ ‖w z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp only [w, normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re,
        ofReal_im, re_ofNat, im_ofNat]
      nlinarith [mul_le_mul_of_nonneg_left (hb z hz) hM.le]
    rw [mem_closedBall, Pi.div_apply, Pi.div_apply, hg0, zero_div, dist_zero_right,
      norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  have hh := norm_deriv_le_div_of_mapsTo_ball hd ht hr
  have h0 := hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hw0 : HasDerivAt w (-deriv g 0) 0 := h0.hasDerivAt.const_sub _
  rw [(h0.hasDerivAt.div hw0 (hw 0 (mem_ball_self hr))).deriv, hg0, zero_mul,
    sub_zero, sq, mul_div_mul_right _ _ (hw 0 (mem_ball_self hr)), norm_div] at hh
  rw [show ‖w 0‖ = 2 * M by simp [w,hg0,abs_of_pos hM],
    div_le_iff₀ (by positivity)] at hh
  exact hh.trans_eq (by ring)

theorem primitive_bound {f : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hn : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) r, HasDerivAt g (logDeriv f z) z) ∧
    ∀ z ∈ ball (0 : ℂ) r, (g z).re ≤ Real.log B - Real.log ‖f 0‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hd : DifferentiableOn ℂ (logDeriv f) (ball 0 r) :=
    (hf.deriv isOpen_ball).div hf hn
  obtain ⟨g,hg0,hg⟩ := hd.isExactOn_ball.with_val_at 0 0
  let u := fun z => f z * exp (-g z)
  have hu (z) (hz : z ∈ ball (0 : ℂ) r) : HasDerivAt u 0 z := by
    have h := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (hg z hz).neg.cexp
    refine (show deriv f z * exp ((-g) z) + f z * (exp ((-g) z) * -logDeriv f z) = 0 from ?_) ▸ h
    rw [logDeriv_apply]
    field_simp [hn z hz]
    ring
  have hconst (z) (hz : z ∈ ball (0 : ℂ) r) : u z = u 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (f := u) (fun y hy => (hu y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hu y hy).deriv) hz h0
  refine ⟨g,hg0,hg,?_⟩
  intro z hz
  have hh := congrArg (fun a : ℂ => Real.log ‖a‖) (hconst z hz)
  simp only [u,hg0,neg_zero,exp_zero,mul_one,norm_mul,norm_exp,neg_re,
    Real.log_mul (norm_ne_zero_iff.mpr (hn z hz)) (Real.exp_pos _).ne', Real.log_exp] at hh
  linarith [Real.log_le_log (norm_pos_iff.mpr (hn z hz)) (hb z hz)]

theorem nonvanishing_bound {f : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hn : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hB : ‖f 0‖ < B) :
    ‖logDeriv f 0‖ ≤ 2 * (Real.log B - Real.log ‖f 0‖) / r := by
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨g,hg0,hg,hb'⟩ := primitive_bound hr hf hn hb
  rw [← (hg 0 h0).deriv]
  apply half_plane hr (sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr (hn 0 h0)) hB))
    (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt) hg0 hb'

theorem interior_bound {f : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hn : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    {M ρ : ℝ} (hm : Real.log B - Real.log ‖f 0‖ ≤ M) (hm' : 0 < M) (hp : 0 < ρ)
    {w : ℂ} (hw : ‖w‖ + 2*ρ ≤ r) :
    ‖logDeriv f w‖ ≤ (2*M*r/ρ)/ρ := by
  obtain ⟨g,hg0,hg,hb'⟩ := primitive_bound hr hf hn hb
  have hd : DifferentiableOn ℂ g (ball 0 r) :=
    fun y hy => (hg y hy).differentiableAt.differentiableWithinAt
  have hsub (z : ℂ) (hz : z ∈ closedBall w ρ) : ‖z‖ + ρ ≤ r := by
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith [norm_le_norm_sub_add z w]
  have hi : closure (ball w ρ) ⊆ ball (0 : ℂ) r := by
    rw [closure_ball _ hp.ne']
    exact fun z hz => mem_ball_zero_iff.mpr (by linarith [hsub z hz])
  rw [← (hg w (mem_ball_zero_iff.mpr (by linarith))).deriv]
  apply norm_deriv_le_of_forall_mem_sphere_norm_le hp (hd.mono hi).diffContOnCl
  intro z hz
  have h := hsub z (sphere_subset_closedBall hz)
  have hz' : ‖z‖ < r := by linarith
  have hbc := borelCaratheodory_zero hm' hd (fun u hu => (hb' u hu).trans hm)
    hr (mem_ball_zero_iff.mpr hz') hg0
  apply hbc.trans
  exact (div_le_div_of_nonneg_left (by positivity) hp (by linarith : ρ ≤ r - ‖z‖)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz'.le (by positivity)) hp.le)

/-- Remove one zero, preserving the modulus on the unit circle. -/
def peel (f : ℂ → ℂ) (a z : ℂ) := dslope f a z * (1 - conj a * z)

theorem peel_eq {f : ℂ → ℂ} {a z : ℂ} (ha : f a = 0) (hz : z ≠ a) :
    peel f a z = f z / (z - a) * (1 - conj a * z) := by
  rw [peel, dslope_of_ne _ hz, slope_def_field, ha, sub_zero]

structure DiskData (f : ℂ → ℂ) (B : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (closedBall 0 1)
  bound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ B
  regular : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ z.re → f z ≠ 0

variable {f : ℂ → ℂ} {B r : ℝ} {a : ℂ}

lemma DiskData.origin (hf : DiskData f B) : f 0 ≠ 0 :=
  hf.regular 0 (mem_closedBall_self zero_le_one) le_rfl

lemma DiskData.left (hf : DiskData f B) (hd : ‖a‖ < 1) (ha : f a = 0) : a.re < 0 :=
  lt_of_not_ge fun h => hf.regular a (mem_closedBall_zero_iff.mpr hd.le) h ha

lemma DiskData.remove (hf : DiskData f B) (hd : ‖a‖ < 1) (ha : f a = 0) :
    DiskData (peel f a) B := by
  have hdiff : DifferentiableOn ℂ (peel f a) (closedBall 0 1) :=
    ((differentiableOn_dslope (closedBall_mem_nhds_of_mem
      (mem_ball_zero_iff.mpr hd))).mpr hf.diff).mul (by fun_prop)
  refine ⟨hdiff, ?_, ?_⟩
  · have hcl := closure_ball (0 : ℂ) (one_ne_zero (α := ℝ))
    rw [← hcl] at hdiff ⊢
    apply fun z hz => norm_le_of_forall_mem_frontier_norm_le
      isBounded_ball hdiff.diffContOnCl ?_ hz
    intro w hw
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hw
    have hw' : w ≠ a := by rintro rfl; linarith
    have he : ‖1 - conj a * w‖ = ‖w - a‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_sub, normSq_sub, normSq_one, normSq_mul, normSq_conj,
        ← Complex.sq_norm w, hw, one_pow, one_mul, conj_re, mul_comm (conj a), mul_one]
    rw [peel_eq ha hw', norm_mul, norm_div, he, div_mul_cancel₀ _ (by simp [sub_ne_zero.mpr hw'])]
    exact hf.bound w (mem_closedBall_zero_iff.mpr hw.le)
  · intro w hw hw'
    have hne : w ≠ a := by rintro rfl; exact (hf.left hd ha).not_ge hw'
    rw [peel_eq ha hne]
    apply mul_ne_zero (div_ne_zero (hf.regular w hw hw') (sub_ne_zero.mpr hne))
    apply sub_ne_zero.mpr
    intro e
    have h := congrArg norm e
    rw [norm_one, norm_mul, norm_conj] at h
    exact hd.not_ge (h.trans_le (mul_le_of_le_one_right (norm_nonneg a)
      (mem_closedBall_zero_iff.mp hw)))

lemma peel_norm (ha : f a = 0) (ha' : a ≠ 0) : ‖peel f a 0‖ = ‖f 0‖ / ‖a‖ := by
  simp [peel_eq ha (Ne.symm ha')]

lemma DiskData.deriv_remove (hf : DiskData f B) (ha : f a = 0) (ha' : a ≠ 0) :
    logDeriv (peel f a) 0 = logDeriv f 0 + a⁻¹ - conj a := by
  have he : peel f a =ᶠ[𝓝 0] fun z => f z / (z - a) * (1 - conj a * z) := by
    filter_upwards [isOpen_ne.mem_nhds (Ne.symm ha')] with z hz using peel_eq ha hz
  have h0 := hf.diff.differentiableAt (closedBall_mem_nhds _ zero_lt_one)
  have h1 := (hasDerivAt_id' (0 : ℂ)).sub_const a
  have h2 := ((hasDerivAt_id' (0 : ℂ)).const_mul (conj a)).const_sub 1
  have h3 := h0.hasDerivAt.div h1 (by simp [ha'])
  have hd := (h3.mul h2).congr_of_eventuallyEq he
  rw [logDeriv_apply, hd.deriv, he.eq_of_nhds, logDeriv_apply]
  simp only [Pi.div_apply, zero_sub, mul_zero, sub_zero, mul_one]
  field_simp [hf.origin]
  ring

theorem DiskData.landau_aux (hr : 0 < r) (hr' : r < 1) {C : ℝ} (hC : B < C)
    (n : ℕ) (hf : DiskData f B)
    (hn : Real.log C - Real.log ‖f 0‖ ≤ n * (-Real.log r)) :
    -(logDeriv f 0).re ≤ 2 * (Real.log C - Real.log ‖f 0‖) / r := by
  induction n generalizing f with
  | zero =>
    have h := (hf.bound _ (mem_closedBall_self zero_le_one)).trans_lt hC
    have h' := Real.log_lt_log (norm_pos_iff.mpr hf.origin) h
    norm_num at hn
    linarith
  | succ n ih =>
    by_cases h : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0
    · have hi : ball (0 : ℂ) r ⊆ closedBall 0 1 :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall hr'.le)
      exact (neg_le_abs _).trans ((abs_re_le_norm _).trans
        (nonvanishing_bound hr (hf.diff.mono hi) h (fun z hz =>
          (hf.bound _ (hi hz)).trans hC.le)
          ((hf.bound _ (mem_closedBall_self zero_le_one)).trans_lt hC)))
    push Not at h
    obtain ⟨z,hz,hfz⟩ := h
    have hz' : z ≠ 0 := by rintro rfl; exact hf.origin hfz
    have hd := mem_ball_zero_iff.mp hz
    have hd' := hd.trans hr'
    have hl := Real.log_lt_log (norm_pos_iff.mpr hz') hd
    have hlog : Real.log ‖peel f z 0‖ = Real.log ‖f 0‖ - Real.log ‖z‖ := by
      rw [peel_norm hfz hz', Real.log_div (norm_ne_zero_iff.mpr hf.origin)
        (norm_ne_zero_iff.mpr hz')]
    have hp := ih (hf.remove hd' hfz) (by rw [hlog]; push_cast at hn; linarith)
    rw [hf.deriv_remove hfz hz', sub_re, add_re, conj_re, inv_re, hlog] at hp
    have h1 : z.re / normSq z ≤ z.re := by
      rw [div_le_iff₀ (normSq_pos.mpr hz')]
      have h2 : normSq z ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
      nlinarith [hf.left hd' hfz]
    exact le_trans (by linarith only [h1,hp] :
        -(logDeriv f 0).re ≤ 2 * (Real.log C - (Real.log ‖f 0‖ - Real.log ‖z‖)) / r)
      (div_le_div_of_nonneg_right (by linarith [Real.log_neg (norm_pos_iff.mpr hz') hd']) hr.le)

/-- A one-sided Landau lemma with sharp constant 2. Only the right half of
the disk has to be free of zeros. -/
theorem DiskData.landau (hf : DiskData f B) :
    -(logDeriv f 0).re ≤ 2 * (Real.log B - Real.log ‖f 0‖) := by
  have hB := (norm_pos_iff.mpr hf.origin).trans_le (hf.bound _ (mem_closedBall_self zero_le_one))
  have hu (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
      -(logDeriv f 0).re ≤ 2 * (Real.log B - Real.log ‖f 0‖) / r := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (((Real.continuousAt_log hB.ne').tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi B)) |>.sub_const (Real.log ‖f 0‖) |>.const_mul 2).div_const r)
    filter_upwards [self_mem_nhdsWithin] with C hC
    obtain ⟨n,hn⟩ := exists_nat_gt ((Real.log C - Real.log ‖f 0‖) / (-Real.log r))
    exact hf.landau_aux hr hr' hC n ((div_lt_iff₀ (neg_pos.mpr (Real.log_neg hr hr'))).mp hn).le
  have hh : Tendsto (fun r : ℝ => 2 * (Real.log B - Real.log ‖f 0‖) / r) (𝓝[<] 1)
      (𝓝 (2 * (Real.log B - Real.log ‖f 0‖) / 1)) :=
    tendsto_const_nhds.div nhdsWithin_le_nhds one_ne_zero
  rw [div_one] at hh
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin, Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1) |>
    mem_nhdsWithin_of_mem_nhds] with r hr hr' using hu r hr' hr

/-- Keep the contribution of a single real zero explicitly. -/
theorem DiskData.zero_cost (hf : DiskData f B) {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hz : f (-d) = 0) :
    d⁻¹ - d - (logDeriv f 0).re ≤
      2 * (Real.log B - Real.log ‖f 0‖ + Real.log d) := by
  have h0 : -(d : ℂ) ≠ 0 := by simp [hd.ne']
  have hnorm : ‖-(d : ℂ)‖ = d := by rw [norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have h := (hf.remove (hnorm.trans_lt hd') hz).landau
  rw [hf.deriv_remove hz h0, peel_norm hz h0, hnorm,
    Real.log_div (norm_ne_zero_iff.mpr hf.origin) hd.ne', sub_re, add_re, conj_re,
    inv_neg, ← ofReal_inv, neg_re, ofReal_re, neg_re, ofReal_re] at h
  linarith

end
end PrimeWindow.Disk

open ArithmeticFunction

namespace PrimeWindow.Zeta

noncomputable def D (σ t : ℝ) : ℝ := -(logDeriv riemannZeta (σ + t * I)).re

theorem term_phase (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun n => ↑(Λ n)) (σ + t * I) n).re =
    (Λ n / (n : ℝ) ^ σ) * Real.cos (t * Real.log n) := by
  by_cases hn : n = 0
  · simp [hn,LSeries.term]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term, if_neg hn, cpow_add _ _ hn0, div_mul_eq_div_div,
    div_eq_mul_inv, ← cpow_neg, cpow_def_of_ne_zero hn0 (-(t * I)),
    ← ofReal_natCast n, ← ofReal_cpow hn'.le, ← ofReal_div, re_ofReal_mul, exp_re,
    ← ofReal_log hn'.le]
  simp only [mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im]
  simp [mul_comm t]

theorem D_sum {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    HasSum (fun n : ℕ => Λ n / (n : ℝ)^σ * Real.cos (t * Real.log n)) (D σ t) := by
  have h : 1 < ((σ : ℂ) + t * I).re := by simpa
  have hh : HasSum (LSeries.term (fun n => ↑(Λ n)) (σ + t * I))
      (-logDeriv riemannZeta (σ + t * I)) := by
    rw [logDeriv_apply, ← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div h]
    exact (LSeriesSummable_vonMangoldt h).hasSum
  simpa only [term_phase, neg_re, D] using hasSum_re hh

/-- The polynomial (9 + 10 cos u)^2 (3 + 10 cos u)^2 improves the
ratio between the first and constant coefficients. -/
theorem four_frequencies {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    0 ≤ 14379 * D σ 0 + 24480 * D σ t + 14900 * D σ (2*t) +
      6000 * D σ (3*t) + 1250 * D σ (4*t) := by
  refine HasSum.nonneg ?_ ((((((D_sum hs 0).mul_left 14379).add
    ((D_sum hs t).mul_left 24480)).add ((D_sum hs (2*t)).mul_left 14900)).add
    ((D_sum hs (3*t)).mul_left 6000)).add ((D_sum hs (4*t)).mul_left 1250))
  intro n
  have h4 (x : ℝ) : Real.cos (4*x) = 2*(2*Real.cos x^2 - 1)^2 - 1 := by
    rw [show 4*x = 2*(2*x) by ring, Real.cos_two_mul, Real.cos_two_mul]
  simp only [zero_mul, Real.cos_zero, mul_one, mul_assoc 2 t, mul_assoc 3 t, mul_assoc 4 t,
    h4, Real.cos_two_mul, Real.cos_three_mul]
  have h : 0 ≤ Λ n / (n : ℝ)^σ := div_nonneg vonMangoldt_nonneg (by positivity)
  let c := Real.cos (t * Real.log n)
  exact (mul_nonneg h (mul_nonneg (sq_nonneg (9 + 10*c)) (sq_nonneg (3 + 10*c)))).trans_eq
    (by unfold c; ring)

open MeasureTheory Asymptotics Set

noncomputable section

def rem (s : ℂ) := ∫ u : ℝ in Ioi 1, (Complex.ofReal (Int.fract u)) * (u : ℂ)^(-(s+1))

theorem rem_norm {s : ℂ} (hs : 0 < s.re) : ‖rem s‖ ≤ 1 / s.re := by
  have ht : -(s.re + 1) < -1 := by linarith
  have he : (∫ u : ℝ in Ioi 1, u^(-(s.re+1))) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt ht zero_lt_one, Real.one_rpow, neg_add, neg_add_cancel_right,
      neg_div_neg_eq]
  rw [← he]
  apply norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt ht zero_lt_one)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have h : 0 < u := lt_trans zero_lt_one hu
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Int.fract_nonneg _),
    norm_cpow_eq_rpow_re_of_pos h, neg_re, add_re, one_re]
  exact mul_le_of_le_one_left (by positivity) (Int.fract_lt_one _).le

theorem rem_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ rem s := by
  let F : ℝ → ℂ := (Ioi 1).indicator (fun u : ℝ => (Complex.ofReal (Int.fract u)))
  have he : rem = fun z => mellin F (-z) := by
    funext z
    simp only [mellin,F,smul_eq_mul, ← Set.indicator_mul_right _ (fun t : ℝ => (t : ℂ)^(-z-1)),
      setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one, rem]
    simp only [neg_add, sub_eq_add_neg, mul_comm]
  have hF : ∀ u, ‖F u‖ ≤ 1 := by
    intro u
    by_cases hu : u ∈ Ioi (1 : ℝ)
    · simp only [F,indicator_of_mem hu,norm_real,Real.norm_of_nonneg (Int.fract_nonneg u)]
      exact (Int.fract_lt_one _).le
    · simp [F,hu]
  have hm : Measurable F :=
    (continuous_ofReal.measurable.comp measurable_fract).indicator measurableSet_Ioi
  have hl : LocallyIntegrableOn F (Ioi 0) := by
    have h1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := continuousOn_const
    apply (h1.locallyIntegrableOn measurableSet_Ioi).mono hm.aestronglyMeasurable
    exact Eventually.of_forall fun u => by simpa using hF u
  have ht : F =O[atTop] fun u : ℝ => u^(-(0 : ℝ)) := by
    exact isBigO_iff.mpr ⟨1,Eventually.of_forall fun u => by simpa using hF u⟩
  have hb : F =O[𝓝[>] 0] fun u : ℝ => u^(-((-s).re - 1)) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with u hu
    simp [F,show u ≤ 1 from le_of_lt hu]
  rw [he]
  exact (mellin_differentiableAt_of_isBigO_rpow hl ht (by simp [hs]) hb
    (by linarith)).comp s (differentiableAt_id.neg)

theorem euler_right {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * (1 / (s-1) - rem s) := by
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) = n := by
    simp [Nat.card_Icc]
  have hO : (fun n => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n => (n : ℝ)^(1 : ℝ) := by
    exact isBigO_iff.mpr ⟨1,Eventually.of_forall fun n => by simp⟩
  have hn : (-s).re < -1 := by simp [hs]
  have hm : (-(s+1)).re < -1 := by simp; linarith
  have hi : IntegrableOn (fun u : ℝ => ofReal (Int.fract u) * (u : ℂ)^(-(s+1))) (Ioi 1) := by
    apply (integrableOn_Ioi_cpow_of_lt hm zero_lt_one).bdd_mul (c := 1)
    · exact (continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
    · exact Eventually.of_forall fun u => by
        rw [norm_real, Real.norm_of_nonneg (Int.fract_nonneg u)]
        exact (Int.fract_lt_one u).le
  have he : (∫ u : ℝ in Ioi 1, (u : ℂ)^(-s)) = 1 / (s-1) := by
    rw [integral_Ioi_cpow_of_lt hn zero_lt_one, ofReal_one, one_cpow,
      show -s+1 = -(s-1) by ring, neg_div_neg_eq]
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.mpr hs) hO,
    ← he, rem, ← integral_sub (integrableOn_Ioi_cpow_of_lt hn zero_lt_one) hi]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have he' : (u : ℂ)^(-s) = (u : ℂ) * (u : ℂ)^(-(s+1)) := by
    nth_rw 1 [show -s = 1 + -(s+1) by ring]
    rw [cpow_add _ _ (by exact_mod_cast hu0.ne'), cpow_one]
  dsimp only
  rw [hsum, he', ← sub_mul, Int.fract, ← Int.natCast_floor_eq_floor hu0.le]
  push_cast
  ring

/-- Zeta with the elementary factor s/(s-1) removed. -/
def F (s : ℂ) := 1 - (s-1) * rem s

lemma F_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ F s :=
  (differentiableAt_const _).sub ((differentiableAt_id.sub_const _).mul (rem_diff hs))

theorem F_eq {s : ℂ} (hs : 0 < s.re) (hs' : s ≠ 1) :
    (s-1) * riemannZeta s = s * F s := by
  let U := {z : ℂ | 0 < z.re}
  let g := fun z => (z-1) * riemannZeta z
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  have hg : DifferentiableOn ℂ g (U \ {1}) :=
    (differentiableOn_id.sub_const 1).mul (differentiableOn_riemannZeta.mono
      (fun _ h => h.2))
  have hL : (fun z => g z - g 1) =o[𝓝[≠] (1 : ℂ)] fun z => (z - 1)⁻¹ := by
    apply isLittleO_of_tendsto
    · intro x hx
      simp only [inv_eq_zero, sub_eq_zero] at hx
      simp [hx]
    simp only [div_inv_eq_mul]
    have h := (riemannZeta_residue_one.sub_const (g 1)).mul
      ((tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (α := ℂ) (x := 𝓝 (1 : ℂ)))).sub_const 1)
    simpa [g] using h
  have hh := differentiableOn_update_limUnder_of_isLittleO (ho.mem_nhds h1) hg hL
  have hd : DifferentiableOn ℂ (fun z => z * F z) U :=
    differentiableOn_id.mul (fun _ h => (F_diff h).differentiableWithinAt)
  have hc : Convex ℝ U := convex_halfSpace_gt reLm.isLinear 0
  have h := (hh.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd ho) hc.isPreconnected (z₀ := 2) (by simp [U]) (by
      filter_upwards [continuous_re.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with z hz
      change 1 < z.re at hz
      have hn : z ≠ 1 := by rintro rfl; simp at hz
      rw [Function.update_of_ne hn]
      dsimp [g,F]
      rw [euler_right hz]
      field_simp [sub_ne_zero.mpr hn]) (show s ∈ U from hs)
  rwa [Function.update_of_ne hs'] at h

theorem F_small {s : ℂ} (hs : 0 < s.re) :
    ‖F s - 1‖ ≤ ‖s - 1‖ / s.re := by
  rw [F, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (rem_norm hs) (norm_nonneg _)

theorem F_ne {s : ℂ} (hs : 1 < s.re) : F s ≠ 0 := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  intro h
  have hh := F_eq (zero_lt_one.trans hs) hn
  rw [h, mul_zero] at hh
  exact mul_ne_zero (sub_ne_zero.mpr hn) (riemannZeta_ne_zero_of_one_le_re hs.le) hh

theorem moebius_norm {s : ℂ} (hs : 1 < s.re) :
    1 ≤ ‖riemannZeta s‖ * ‖riemannZeta s.re‖ := by
  have he := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at he
  have hr : 1 < (s.re : ℂ).re := hs
  calc
    1 = ‖riemannZeta s‖ * ‖LSeries (fun n => (moebius n : ℂ)) s‖ := by
      rw [← norm_mul,he,norm_one]
    _ ≤ ‖riemannZeta s‖ * ‖riemannZeta s.re‖ := by
      gcongr
      have hh : riemannZeta s.re = ofReal (∑' n : ℕ, 1 / (n : ℝ)^s.re) := by
        rw [zeta_eq_tsum_one_div_nat_cpow hr, ofReal_tsum]
        simp only [ofReal_div,ofReal_one, ofReal_cpow (Nat.cast_nonneg _),ofReal_natCast]
      rw [hh, Complex.norm_of_nonneg (tsum_nonneg fun _ => by positivity)]
      apply (norm_tsum_le_tsum_norm (LSeriesSummable_moebius_iff.mpr hs).norm).trans
      apply Summable.tsum_le_tsum _ (LSeriesSummable_moebius_iff.mpr hs).norm
        (Real.summable_one_div_nat_rpow.mpr hs)
      intro n
      by_cases hn : n = 0
      · rw [LSeries.term, if_pos hn, norm_zero]
        positivity
      have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [LSeries.term, if_neg hn, norm_div, norm_intCast, ← ofReal_natCast n,
        norm_cpow_eq_rpow_re_of_pos hp]
      exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one) (by positivity)

theorem large_real {σ : ℝ} (hs : 1 < σ) (hs' : σ ≤ 2) :
    ‖riemannZeta σ‖ ≤ 3 / (σ-1) := by
  have hp : 0 < σ := by linarith
  have h := F_eq (s := (σ : ℂ)) hp (by exact_mod_cast hs.ne')
  have hσ : ‖(σ : ℂ) - 1‖ = σ-1 := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  have hb : ‖F σ‖ ≤ 1 + (σ-1) / σ := by
    have hu := F_small (s := σ) hp
    rw [hσ,ofReal_re] at hu
    linarith [norm_le_norm_sub_add (F σ) 1, norm_one (α := ℂ)]
  have he := congrArg norm h
  rw [norm_mul, norm_mul, hσ, Complex.norm_of_nonneg hp.le] at he
  rw [le_div_iff₀ (by linarith),mul_comm,he]
  have hh := mul_le_mul_of_nonneg_left hb hp.le
  rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne'] at hh
  linarith

theorem F_min {s : ℂ} (hs : 1 < s.re) (hs' : s.re ≤ 2) :
    (s.re - 1)^2 / 6 ≤ ‖F s‖ := by
  have h : 0 < s.re - 1 := by linarith
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  have hu := (moebius_norm hs).trans (mul_le_mul_of_nonneg_left
    (large_real hs hs') (norm_nonneg _))
  rw [← mul_div_assoc, le_div_iff₀ h] at hu
  have he := congrArg norm (F_eq (zero_lt_one.trans hs) hn)
  rw [norm_mul,norm_mul] at he
  have ha : s.re - 1 ≤ ‖s-1‖ := by simpa using re_le_norm (s-1)
  have hb : (s.re - 1) * ‖s‖ ≤ 2 * ‖s-1‖ := by
    have hh := norm_le_norm_sub_add s 1
    rw [norm_one] at hh
    nlinarith [norm_nonneg (s-1)]
  have hs0 : 0 < ‖s‖ := lt_of_lt_of_le (by linarith) (re_le_norm s)
  apply le_of_mul_le_mul_left _ hs0
  linarith only [he, mul_le_mul hb hu (by linarith) (by positivity)]

theorem D_split {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s = s⁻¹ + logDeriv F s - (s-1)⁻¹ := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have he : (fun z => (z-1)*riemannZeta z) =ᶠ[𝓝 s] fun z => z * F z := by
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (zero_lt_one.trans hs)), isOpen_ne.mem_nhds hn] with z hz hz'
    exact F_eq hz hz'
  have h : logDeriv (fun z => (z-1)*riemannZeta z) s = logDeriv (fun z => z*F z) s :=
    congrArg₂ (· / ·) he.deriv_eq he.eq_of_nhds
  rw [logDeriv_mul (f := fun z => z-1) s (sub_ne_zero.mpr hn) (riemannZeta_ne_zero_of_one_le_re hs.le)
      (differentiableAt_id.sub_const _) (differentiableAt_riemannZeta hn),
      logDeriv_mul (f := fun z => z) s h0 (F_ne hs) differentiableAt_id (F_diff (zero_lt_one.trans hs))] at h
  simp only [logDeriv_apply, ((hasDerivAt_id' s).sub_const (1 : ℂ)).deriv,
    deriv_id'', one_div] at h
  rw [logDeriv_apply, logDeriv_apply]
  linear_combination h

/-- All parameters needed for the Landau argument. -/
structure Params (s : ℂ) (X : ℝ) : Prop where
  big : 11 ≤ X
  realPart : (s.re - 1) * (40*X) = 1
  upper : Real.log (|s.im| + 4) + 13 ≤ X

def majorant (s : ℂ) (X : ℝ) := (|s.im| + 4) * (40 * X)
def localF (s z : ℂ) := F (s + z)

variable {s : ℂ} {X : ℝ}

theorem Params.pos (h : Params s X) : 0 < X := by linarith [h.big]

theorem Params.re (h : Params s X) : 1 < s.re ∧ s.re ≤ 2 := by
  constructor
  · exact sub_pos.mp (pos_of_mul_pos_left (by linarith [h.realPart])
      (by linarith [h.big] : 0 ≤ 40*X))
  · nlinarith [h.realPart, h.big]

theorem Params.disk (h : Params s X) : Disk.DiskData (localF s) (majorant s X) := by
  have hr (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : s.re - 1 ≤ (s + z).re := by
    rw [add_re]
    linarith [neg_le_abs z.re, abs_re_le_norm z,mem_closedBall_zero_iff.mp hz]
  have hp (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : 0 < (s + z).re :=
    (sub_pos.mpr h.re.1).trans_le (hr z hz)
  constructor
  · intro z hz
    exact ((F_diff (hp z hz)).comp z (differentiableAt_const _ |>.add
      differentiableAt_id)).differentiableWithinAt
  · intro z hz
    have hz1 : ‖s+z-1‖ ≤ |s.im|+2 := by
      rw [add_sub_right_comm]
      have he := norm_le_abs_re_add_abs_im (s-1)
      rw [sub_re, one_re, sub_im, one_im, sub_zero, abs_of_pos (sub_pos.mpr h.re.1)] at he
      linarith [h.re.2, norm_add_le (s-1) z, mem_closedBall_zero_iff.mp hz]
    have hdiv : 1 / (s+z).re ≤ 40 * X := by
      rw [div_le_iff₀ (hp z hz),mul_comm]
      exact h.realPart.ge.trans (mul_le_mul_of_nonneg_right (hr z hz) (by linarith [h.big]))
    have hb := F_small (hp z hz)
    rw [div_eq_mul_one_div] at hb
    rw [localF,majorant]
    have ht := mul_le_mul hz1 hdiv (div_nonneg zero_le_one (hp z hz).le) (by positivity)
    linarith [norm_le_norm_sub_add (F (s+z)) 1,norm_one (α := ℂ),h.big]
  · intro z _ hz
    apply F_ne
    rw [add_re]
    linarith [h.re.1]

lemma local_deriv (hs : 1 < s.re) : logDeriv (localF s) 0 = logDeriv F s := by
  have hh : DifferentiableAt ℂ F (s+0) := by rw [add_zero]; exact F_diff (zero_lt_one.trans hs)
  change logDeriv (F ∘ (fun z => s+z)) 0 = _
  rw [logDeriv_comp hh ((hasDerivAt_id' (0 : ℂ)).const_add s).differentiableAt,
    ((hasDerivAt_id' (0 : ℂ)).const_add s).deriv, add_zero, mul_one]

theorem Params.logs (h : Params s X) :
    2 * (Real.log (majorant s X) - Real.log ‖localF s 0‖) ≤ 3.5 * X := by
  have hx := h.pos
  have hp := sub_pos.mpr h.re.1
  have hh := Real.log_le_log (by positivity) (F_min h.re.1 h.re.2)
  have he := congrArg Real.log h.realPart
  rw [Real.log_mul hp.ne' (by positivity),Real.log_one] at he
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at hh
  have h6 : Real.log 6 ≤ 2 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have h40 : Real.log (40*X) ≤ X/4 + 3.5 := by
    have he' := Real.log_le_sub_one_of_pos (show 0 < X/10 by positivity)
    rw [Real.log_div hx.ne' (by norm_num), show (10 : ℝ) = 2*5 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at he'
    rw [Real.log_mul (by norm_num) hx.ne',show (40 : ℝ) = 2^3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9,h.big]
  rw [majorant, Real.log_mul (by positivity) (by positivity),localF,add_zero]
  push_cast at hh
  linarith [h.upper]

theorem Params.deriv (h : Params s X) :
    -(logDeriv F s).re ≤ 3.5 * X := by
  have hh := h.disk.landau.trans h.logs
  rwa [local_deriv h.re.1] at hh

theorem Params.zero (h : Params s X) {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hz : F (s-d) = 0) :
    -(logDeriv F s).re ≤ 3.5 * X + d - d⁻¹ := by
  have hh := h.disk.zero_cost hd hd' (show localF s (-d) = 0 by
    rw [localF, ← sub_eq_add_neg,hz])
  rw [local_deriv h.re.1] at hh
  linarith [h.logs, Real.log_neg hd hd']

theorem D_le (hs : 1 < s.re) :
    -(logDeriv riemannZeta s).re ≤ -(logDeriv F s).re + (s-1)⁻¹.re := by
  rw [D_split hs,sub_re,add_re]
  have h : 0 ≤ s⁻¹.re := by rw [inv_re]; exact div_nonneg (by linarith) (normSq_nonneg _)
  linarith

theorem D_pole (h : Params s X) :
    -(logDeriv riemannZeta s).re ≤ 43.5 * X := by
  have hp : 0 < ‖s-1‖ := by
    have hh := re_le_norm (s-1)
    rw [sub_re,one_re] at hh
    linarith [h.re.1]
  have hh : (s-1)⁻¹.re ≤ 40*X := by
    apply (re_le_norm _).trans
    rw [norm_inv,inv_eq_one_div, div_le_iff₀ hp,mul_comm]
    have ha := re_le_norm (s-1)
    rw [sub_re,one_re] at ha
    exact h.realPart.ge.trans (mul_le_mul_of_nonneg_right ha (by linarith [h.big]))
  linarith [D_le h.re.1,h.deriv]

theorem D_high (hs : 1 < s.re) (ht : 1/2 ≤ |s.im|) :
    -(logDeriv riemannZeta s).re ≤ -(logDeriv F s).re + 2 := by
  have hh := abs_im_le_norm (s-1)
  rw [sub_im,one_im,sub_zero] at hh
  have hu : (s-1)⁻¹.re ≤ 2 := by
    apply (re_le_norm _).trans
    rw [norm_inv,inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  linarith [D_le hs]

def point (σ t : ℝ) : ℂ := σ + t * I
@[simp] lemma point_re (σ t : ℝ) : (point σ t).re = σ := by simp [point]
@[simp] lemma point_im (σ t : ℝ) : (point σ t).im = t := by simp [point]

theorem four_bound {t σ : ℝ} (hX : 11 ≤ X)
    (hs : (σ-1)*(40*X) = 1) (ht : 1/2 ≤ |t|)
    (hu : Real.log (4*|t| + 4) + 13 ≤ X) :
    -29 * X ≤ D σ t := by
  have hp (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 4) : Params (point σ (a*t)) X := by
    refine ⟨hX, by rwa [point_re], ?_⟩
    rw [point_im, abs_mul, abs_of_nonneg ha]
    exact le_trans (add_le_add_left (Real.log_le_log (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_right ha' (abs_nonneg t)) _)) _) hu
  have h0 := hp 0 le_rfl (by norm_num)
  rw [zero_mul] at h0
  have hw (a : ℝ) (ha : 1 ≤ a) (ha' : a ≤ 4) : D σ (a*t) ≤ 3.5 * X + 2 := by
    have hh := hp a (by linarith) ha'
    exact (D_high hh.re.1 (by
      rw [point_im,abs_mul,abs_of_pos (by linarith : 0 < a)]
      nlinarith)).trans (add_le_add_left hh.deriv _)
  have hd : D σ 0 ≤ 43.5 * X := D_pole h0
  have hs' := h0.re.1
  rw [point_re] at hs'
  linarith only [hX,hd,four_frequencies hs' t,hw 2 (by norm_num) (by norm_num),
    hw 3 (by norm_num) (by norm_num), hw 4 (by norm_num) le_rfl]

/-- A uniform nonvanishing estimate in a finite rectangle. -/
theorem no_zero {z : ℂ} (hX : 11 ≤ X)
    (hu : Real.log (4 * |z.im| + 4) + 13 ≤ X)
    (hz : 1 - 1/(200*X) ≤ z.re) : F z ≠ 0 := by
  have hx : 0 < X := by linarith
  have h1 : 0.99 ≤ z.re := by
    have hb : 1/(200*X) ≤ 0.01 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  by_cases hh : 1 < z.re
  · exact F_ne hh
  by_cases ht : |z.im| < 1/2
  · have he := F_small (s := z) (by linarith)
    have hb := norm_le_abs_re_add_abs_im (z-1)
    rw [sub_re, one_re, sub_im, one_im, sub_zero, abs_of_nonpos (by linarith : z.re-1 ≤ 0)] at hb
    intro h
    rw [h,zero_sub,norm_neg,norm_one,le_div_iff₀ (by linarith)] at he
    linarith
  let σ := 1 + 1/(40*X)
  have hs : (σ-1)*(40*X) = 1 := by
    unfold σ
    rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
  have hp : Params (point σ z.im) X := by
    refine ⟨hX, by rwa [point_re], ?_⟩
    rw [point_im]
    exact le_trans (add_le_add_left (Real.log_le_log (by positivity)
      (by linarith [abs_nonneg z.im] : |z.im|+4 ≤ 4*|z.im|+4)) _) hu
  let d := σ - z.re
  have hd : 0 < d := by
    have he := hp.re.1
    rw [point_re] at he
    unfold d
    linarith
  have hd' : d*(200*X) ≤ 6 := by
    rw [sub_le_comm, le_div_iff₀ (by positivity)] at hz
    unfold d
    linarith
  have hd1 : d < 1 := by nlinarith
  have hdinv : 33*X ≤ d⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ hd]
    linarith
  intro h
  have he : point σ z.im - d = z := by
    apply Complex.ext <;> simp [d]
  have hb := hp.zero hd hd1 (by rw [he,h])
  have hu' := D_high hp.re.1 (by rw [point_im]; exact le_of_not_gt ht)
  have hl : -29*X ≤ -(logDeriv riemannZeta (point σ z.im)).re :=
    four_bound hX hs (le_of_not_gt ht) hu
  linarith

theorem log_derivative_inner (h : Params s X)
    (hu : Real.log (4 * |s.im| + 8) + 13 ≤ X)
    {w : ℂ} (hw : ‖w‖ * (400 * X) ≤ 11) :
    ‖logDeriv F (s + w)‖ ≤ 80000 * X^2 := by
  have hx := h.pos
  let r := 12 / (400*X)
  let ρ := 1 / (800*X)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by
    unfold r
    rw [div_lt_iff₀ (by positivity)]
    linarith [h.big]
  have hp : 0 < ρ := by unfold ρ; positivity
  have hw' : ‖w‖ + 2*ρ ≤ r := by
    unfold r ρ
    field_simp
    linarith
  have hm : ball (0 : ℂ) r ⊆ closedBall 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr'.le)
  have hn (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : F (s+z) ≠ 0 ∧ 0 < (s+z).re := by
    have hnorm := mem_ball_zero_iff.mp hz
    have hi : |(s+z).im| ≤ |s.im| + 1 := by
      rw [add_im]
      linarith [abs_add_le s.im z.im,abs_im_le_norm z]
    have h1 : 1 - 1/(200*X) ≤ (s+z).re := by
      have h2 : -r ≤ z.re := by linarith [neg_le_abs z.re, abs_re_le_norm z]
      rw [add_re]
      apply le_trans _ (add_le_add_right h2 s.re)
      unfold r
      field_simp
      linarith [h.realPart]
    have h2 : 1/(200*X) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith [h.big]
    refine ⟨no_zero h.big ?_ h1,by linarith⟩
    exact le_trans (add_le_add_left (Real.log_le_log (by positivity)
      (by linarith : 4*|(s+z).im|+4 ≤ 4*|s.im|+8)) _) hu
  have hd := Disk.interior_bound hr (h.disk.diff.mono hm) (fun z hz => (hn z hz).1)
    (fun z hz => h.disk.bound z (hm hz)) (M := 1.75*X) (by linarith [h.logs])
    (by positivity) hp hw'
  have hdiff := F_diff (hn w (mem_ball_zero_iff.mpr (by linarith))).2
  have he : logDeriv (localF s) w = logDeriv F (s+w) := by
    change logDeriv (F ∘ (fun z => s+z)) w = _
    rw [logDeriv_comp hdiff ((hasDerivAt_id' w).const_add s).differentiableAt,
      ((hasDerivAt_id' w).const_add s).deriv,mul_one]
  rw [he] at hd
  apply hd.trans
  unfold r ρ
  field_simp
  nlinarith

/-- A uniform estimate throughout a narrow vertical strip, including the pole
after its singular part is subtracted. -/
def regularPart (z : ℂ) := -logDeriv F z - z⁻¹

theorem strip_estimate {z : ℂ} (hX : 11 ≤ X)
    (hu : Real.log (4 * |z.im| + 8) + 13 ≤ X)
    (hl : 1 - 1/(400*X) ≤ z.re) (hr : z.re ≤ 1 + 1/(40*X)) :
    F z ≠ 0 ∧ ‖regularPart z‖ ≤ 80001 * X^2 := by
  have hx : 0 < X := by linarith
  have ha : Real.log (4*|z.im|+4) + 13 ≤ X := by
    exact (add_le_add_left (Real.log_le_log (by positivity)
      (by linarith : 4*|z.im|+4 ≤ 4*|z.im|+8)) _).trans hu
  refine ⟨no_zero hX ha ?_, ?_⟩
  · exact le_trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by linarith : 200*X ≤ 400*X)) _) hl
  let σ := 1 + 1/(40*X)
  let s := point σ z.im
  have he : (σ-1)*(40*X) = 1 := by
    unfold σ
    rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
  have hp : Params s X := ⟨hX, by simpa only [s,point_re] using he,
    by
      rw [show s.im = z.im from point_im _ _]
      exact (add_le_add_left (Real.log_le_log (by positivity)
        (by linarith [abs_nonneg z.im] : |z.im|+4 ≤ 4*|z.im|+4)) _).trans ha⟩
  have hw : ‖z - s‖ * (400*X) ≤ 11 := by
    have hh := norm_le_abs_re_add_abs_im (z-s)
    rw [sub_re,sub_im,show s.re = σ from point_re _ _, show s.im = z.im from point_im _ _,
      sub_self, abs_zero,add_zero,abs_of_nonpos (sub_nonpos.mpr hr)] at hh
    rw [sub_le_comm,le_div_iff₀ (by positivity)] at hl
    linarith [mul_le_mul_of_nonneg_right hh hx.le]
  have hh := log_derivative_inner hp (by simpa only [s,point_im] using hu) hw
  rw [add_sub_cancel] at hh
  have hz : 1/2 ≤ ‖z‖ := by
    have h1 : 1/(400*X) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith [re_le_norm z]
  have hi : ‖z⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  nlinarith

theorem regularPart_diff {z : ℂ} (hp : 0 < z.re) (hn : F z ≠ 0) :
    DifferentiableAt ℂ regularPart z := by
  have hz : z ≠ 0 := by rintro rfl; simp at hp
  have hd : DifferentiableOn ℂ F {z | 0 < z.re} :=
    fun _ h => (F_diff h).differentiableWithinAt
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hd' := (hd.deriv ho).differentiableAt (ho.mem_nhds hp)
  exact (hd'.div (F_diff hp) hn).neg.sub (differentiableAt_id.inv hz)

theorem regularPart_series {z : ℂ} (hz : 1 < z.re) :
    LSeries (fun n => ↑(Λ n)) z = (z-1)⁻¹ + regularPart z := by
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz, neg_div, ← logDeriv_apply,
    D_split hz,regularPart]
  ring

end
end PrimeWindow.Zeta

end

section

open Complex Set
open scoped Interval
namespace PrimeWindow.Zeta
noncomputable section

variable {a b T : ℝ}

theorem rectangle {f : ℂ → ℂ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hd : DifferentiableOn ℂ f (Icc a b ×ℂ Icc (-T) T)) {V H : ℝ}
    (hv : ∀ t : ℝ, |t| ≤ T → ‖f (point a t)‖ ≤ V)
    (hh : ∀ x : ℝ, x ∈ Icc a b → ∀ t : ℝ, |t| = T → ‖f (point x t)‖ ≤ H) :
    ‖∫ t : ℝ in -T..T, f (point b t)‖ ≤ V*(2*T) + 2*H*(b-a) := by
  have ht : -T ≤ T := by linarith
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn f (point a (-T))
    (point b T) (by simpa only [point_re,point_im,uIcc_of_le hab,uIcc_of_le ht] using hd)
  simp only [point_re,point_im] at hc
  let A := ∫ x : ℝ in a..b, f (point x (-T))
  let B := ∫ x : ℝ in a..b, f (point x T)
  let L := ∫ t : ℝ in -T..T, f (point a t)
  let R := ∫ t : ℝ in -T..T, f (point b t)
  change A - B + I • R - I • L = 0 at hc
  have he : I • R = I • L - (A - B) := by
    rw [← sub_eq_zero.mp hc]; abel
  have hnorm := norm_sub_le (I • L) (A - B)
  rw [← he,norm_smul,norm_smul,norm_I,one_mul,one_mul] at hnorm
  have hg (t : ℝ) (h : |t| = T) : ‖∫ x : ℝ in a..b, f (point x t)‖ ≤ H*(b-a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    exact hh x ⟨hx.1.le,hx.2⟩ t h
  have hl : ‖L‖ ≤ V*(2*T) := by
    rw [show 2*T = |T- -T| by rw [abs_of_nonneg (by linarith)]; ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht'
    rw [uIoc_of_le ht] at ht'
    exact hv t (abs_le.mpr ⟨ht'.1.le,ht'.2⟩)
  have ha : ‖A‖ ≤ H*(b-a) := hg _ (by rw [abs_neg, abs_of_nonneg hT])
  have hb : ‖B‖ ≤ H*(b-a) := hg _ (abs_of_nonneg hT)
  change ‖R‖ ≤ _
  linarith [norm_sub_le A B]

variable {X : ℝ}

theorem on_box (hX : 11 ≤ X) (hu : Real.log (4*T + 8) + 13 ≤ X)
    (hl : 1 - 1/(400*X) ≤ a) (hr : b ≤ 1 + 1/(40*X))
    {z : ℂ} (hz : z ∈ Icc a b ×ℂ Icc (-T) T) :
    DifferentiableAt ℂ regularPart z ∧ ‖regularPart z‖ ≤ 80001 * X^2 := by
  obtain ⟨⟨h1,h2⟩,hi⟩ := mem_reProdIm.mp hz
  have h3 : |z.im| ≤ T := abs_le.mpr hi
  have ha := hl.trans h1
  have hb : 1 / (400*X) < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have ho : Real.log (4*|z.im|+8) + 13 ≤ X :=
    (add_le_add_left (Real.log_le_log (by positivity) (by linarith)) _).trans hu
  have hh := strip_estimate hX ho ha (h2.trans hr)
  exact ⟨regularPart_diff (by linarith) hh.1,hh.2⟩

/-- Weight for the vertical line integral, with zeta shifted by one. -/
def weight (L v : ℝ) (z : ℂ) : ℂ :=
  exp (L*(z-1) + v*(z-1)^2)

lemma weight_norm (L v x t : ℝ) :
    ‖weight L v (point x t)‖ =
      Real.exp (L*(x-1) + v*((x-1)^2-t^2)) := by
  rw [weight,norm_exp,add_re,re_ofReal_mul,re_ofReal_mul,pow_two,
    mul_re, sub_re,sub_im,one_re,one_im, point_re,point_im,sub_zero,pow_two,pow_two]

def integralError (L v b T : ℝ) :=
  ∫ t : ℝ in -T..T, regularPart (point b t) * weight L v (point b t)

/-- Quantitative rectangular shift of the pole-subtracted integral with
a Gaussian multiplier. v is half the variance in the log coordinate. -/
theorem shift {L v : ℝ} (hX : 11 ≤ X) (hu : Real.log (4*T + 8) + 13 ≤ X)
    (hT : 0 ≤ T) (hl : 1 - 1/(400*X) ≤ a) (hr : b ≤ 1 + 1/(40*X))
    (hab : a ≤ b) (hL : 0 ≤ L) (hv : 0 ≤ v) :
    ‖integralError L v b T‖ ≤
      80001 * X^2 * Real.exp (L*(a-1) + v*(a-1)^2) * (2*T) +
      2 * (80001 * X^2 * Real.exp (L*(b-1) + v*(1-T^2))) * (b-a) := by
  let f := fun z => regularPart z * weight L v z
  have hd : DifferentiableOn ℂ f (Icc a b ×ℂ Icc (-T) T) := by
    intro z hz
    have hw : DifferentiableAt ℂ (weight L v) z := by unfold weight; fun_prop
    exact ((on_box hX hu hl hr hz).1.mul hw).differentiableWithinAt
  apply rectangle hab hT hd
  · intro t ht
    have hz : point a t ∈ Icc a b ×ℂ Icc (-T) T := by
      rw [mem_reProdIm,point_re,point_im]
      exact ⟨⟨le_rfl,hab⟩,abs_le.mp ht⟩
    unfold f
    rw [norm_mul,weight_norm]
    apply mul_le_mul (on_box hX hu hl hr hz).2 _ (by positivity) (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hv (sq_nonneg t)])
  · intro x h t ht
    have hz : point x t ∈ Icc a b ×ℂ Icc (-T) T := by
      rw [mem_reProdIm,point_re,point_im]
      exact ⟨h,abs_le.mp ht.le⟩
    unfold f
    rw [norm_mul,weight_norm]
    apply mul_le_mul (on_box hX hu hl hr hz).2 _ (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have hx : 0 ≤ x := by
      have h1 : 1/(400*X) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith [h.1]
    have hx' : x ≤ 2 := by
      have h1 : 1/(40*X) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith [h.2]
    rw [← ht, sq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [h.2]) hL)
      (mul_le_mul_of_nonneg_left (by nlinarith) hv)

end
end PrimeWindow.Zeta

end

section

open scoped ArithmeticFunction

open Real Finset Chebyshev

namespace PrimeWindow

noncomputable section

def bump (u : ℝ) : ℝ := exp (-2*u^2) - exp (-(u^2)/2) / 4
def testSum (p r : ℕ) : ℝ :=
  ∑' n : ℕ, Λ n / n * bump (p * (log n - log r) - 1)

theorem bump_upper (u : ℝ) : bump u ≤ 1 := by
  unfold bump
  have h : exp (-2*u^2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  linarith [exp_pos (-(u^2)/2)]

theorem bump_tail {u : ℝ} (hu : 1 ≤ u^2) : bump u ≤ 0 := by
  have h : log 4 < 1.5 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  rw [bump,sub_nonpos,le_div_iff₀ (by norm_num)]
  calc
    _ = exp (-2*u^2) * exp (log 4) := by rw [exp_log (by norm_num)]
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith

theorem support_width {p r n : ℕ} (hp : 37 ≤ p) (hr : r.Prime)
    (hn : 0 < n) (h : (p * (log n - log r) - 1)^2 < 1) :
    r < n ∧ (n : ℝ) ≤ top p r := by
  have h37 : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · have h1 : log r < log n :=
      sub_pos.mp (pos_of_mul_pos_right (by nlinarith : 0 < (p:ℝ)*(log n-log r)) hp0.le)
    exact_mod_cast (log_lt_log_iff hr0 hn0).mp h1
  obtain ⟨hy,he⟩ := top_spec (r := r) (by omega : 5 ≤ p)
  have hy0 := hr0.trans_le hy
  have h1 : 2 * top p r ≤ (p : ℝ)*(top p r - r) := by
    linarith [mul_le_mul_of_nonneg_right h37 (sub_nonneg.mpr hy)]
  have h2 := log_le_sub_one_of_pos (div_pos hr0 hy0)
  rw [log_div hr0.ne' hy0.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 hy0.le
  rw [sub_mul,sub_mul, div_mul_cancel₀ _ hy0.ne'] at h3
  apply (log_le_log_iff hn0 hy0).mp
  apply le_of_mul_le_mul_left _ hp0
  apply le_of_mul_le_mul_right _ hy0
  have h4 : (p : ℝ) * (log n - log r) ≤ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h3 hp0.le,h1,mul_le_mul_of_nonneg_right h4 hy0.le]

theorem minorant {p r : ℕ} (hp : 37 ≤ p) (hr : r.Prime) :
    r * testSum p r ≤ ψ (top p r) - ψ r := by
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hy := (top_spec (r := r) (by omega : 5 ≤ p)).1
  let s := Ioc 0 ⌊top p r⌋₊ \ Ioc 0 r
  have hsub : Ioc 0 r ⊆ Ioc 0 ⌊top p r⌋₊ := Ioc_subset_Ioc_right (Nat.le_floor hy)
  have he : ψ (top p r) - ψ r = ∑ n ∈ s, Λ n := by
    rw [psi,psi,Nat.floor_natCast,← sum_sdiff hsub,add_sub_cancel_right]
  let f := fun n : ℕ => Λ n / n * bump (p * (log n - log r) - 1)
  let g := fun n : ℕ => if n ∈ s then Λ n / r else 0
  have h0 : ∀ n ∉ s, g n = 0 := by intro n hn; simp [g,hn]
  change (r : ℝ) * (∑' n, f n) ≤ _
  by_cases hh : Summable f
  · have hfg (n : ℕ) : f n ≤ g n := by
      have ha : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
      have hb : 0 ≤ Λ n / (n:ℝ) := by positivity
      by_cases hn : n ∈ s
      · have hmem := mem_sdiff.mp hn
        have hnr : r < n := lt_of_not_ge fun h =>
          hmem.2 (mem_Ioc.mpr ⟨(mem_Ioc.mp hmem.1).1,h⟩)
        rw [show g n = Λ n / r by simp [g,hn]]
        exact (mul_le_of_le_one_right hb (bump_upper _)).trans
          (div_le_div_of_nonneg_left ha hr0 (by exact_mod_cast hnr.le))
      rw [h0 n hn]
      by_cases hz : n = 0
      · simp [f,hz]
      apply mul_nonpos_of_nonneg_of_nonpos hb
      apply bump_tail
      by_contra! h
      obtain ⟨h1,h2⟩ := support_width hp hr (Nat.pos_of_ne_zero hz) h
      exact hn (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,Nat.le_floor h2⟩,
        fun h' => h1.not_ge (mem_Ioc.mp h').2⟩)
    have ht := hh.tsum_le_tsum hfg (summable_of_ne_finset_zero h0)
    rw [tsum_eq_sum h0] at ht
    have he' : ∑ n ∈ s, g n = (∑ n ∈ s, Λ n) / r := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun n hn => if_pos hn
    rw [he'] at ht
    rw [he,mul_comm]
    exact (le_div_iff₀ hr0).mp ht
  · rw [tsum_eq_zero_of_not_summable hh, mul_zero]
    exact sub_nonneg.mpr (psi_mono hy)

theorem of_gaussian {p r : ℕ} (hp : 37 ≤ p) (hr : r.Prime)
    (hs : 50^(p^2) ≤ 4*r^2)
    (hb : 1 ≤ 100 * p * testSum p r) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r := by
  have hp5 : 5 ≤ p := by omega
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have h37 : (37:ℝ) ≤ p := by exact_mod_cast hp
  have hl := scale hp5 hr hs
  obtain ⟨hy,he⟩ := top_spec (r := r) hp5
  have hyt : top p r ≤ 2*r := by
    linarith [mul_le_mul_of_nonneg_right h37 (sub_nonneg.mpr hy)]
  have hlog : (p : ℝ) ≤ log (top p r) := by nlinarith [log_le_log hr0 hy]
  apply finish hp5 hr (by nlinarith)
  have hgain := minorant hp hr
  have hn := sub_nonneg.mpr (psi_mono hy)
  linarith only [mul_le_mul_of_nonneg_right hb hr0.le,hyt,hr0,
    mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α := ℝ) p),
    mul_le_mul_of_nonneg_right hlog hn]

end
end PrimeWindow

end

section

open Complex MeasureTheory Filter
open scoped ArithmeticFunction
namespace PrimeWindow.Zeta
noncomputable section

def coefficient (n : ℕ) := ofReal (Λ n)

def component (L v b : ℝ) (n : ℕ) (t : ℝ) :=
  LSeries.term coefficient (point b t) n * weight L v (point b t)

def mass (L v : ℝ) (n : ℕ) : ℝ :=
  Λ n / n * Real.exp (-(L - Real.log n)^2 / (4*v))

def vertical (L v b : ℝ) :=
  ∫ t : ℝ, LSeries coefficient (point b t) * weight L v (point b t)

theorem complete_square (L b t : ℝ) {v : ℝ} (hv : 0 < v) (n : ℕ) :
    component L v b n t =
      (mass L v n : ℂ) *
        exp (-v * ((t : ℂ) + ((-(b-1) - (L-Real.log n)/(2*v) : ℝ) : ℂ) * I)^2) := by
  by_cases hn : n = 0
  · simp [component,LSeries.term,hn,mass]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [component,LSeries.term,if_neg hn,weight,coefficient,
    cpow_def_of_ne_zero hn', div_eq_mul_inv, ← exp_neg, mul_assoc, ← exp_add,
    mass,ofReal_mul,ofReal_div,ofReal_natCast,ofReal_exp,mul_assoc, ← exp_add]
  rw [div_eq_mul_inv]
  have h1 : (n : ℂ)⁻¹ = exp (-(Real.log n : ℝ) : ℂ) := by
    rw [exp_neg, ofReal_log (Nat.cast_nonneg n), ofReal_natCast,exp_log hn']
  rw [h1,mul_assoc,← exp_add]
  congr 2
  unfold point
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem component_integral (L b : ℝ) {v : ℝ} (hv : 0 < v) (n : ℕ) :
    (∫ t : ℝ, component L v b n t) =
      ofReal (mass L v n * Real.sqrt (Real.pi / v)) := by
  simp_rw [complete_square L b _ hv n]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I
    (b := v) hv,ofReal_mul, Real.sqrt_eq_rpow,ofReal_cpow (by positivity)]
  push_cast
  rfl

theorem integral_as_sum (L : ℝ) {v b : ℝ} (hv : 0 < v) (hb : 1 < b) :
    HasSum (fun n => mass L v n * Real.sqrt (Real.pi / v)) (vertical L v b).re := by
  let C := Real.exp (L*(b-1) + v*(b-1)^2)
  let B := fun n => ‖LSeries.term coefficient (b : ℂ) n‖ * C
  have hsum : Summable B :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := b) hb).norm.mul_right C
  have hc (n : ℕ) : Continuous (component L v b n) := by
    change Continuous (fun t => component L v b n t)
    simp_rw [complete_square L b _ hv n]
    fun_prop
  have hbound (n : ℕ) (t : ℝ) :
      ‖component L v b n t‖ = B n * Real.exp (-v*t^2) := by
    rw [component,norm_mul,weight_norm]
    have hn : ‖LSeries.term coefficient (point b t) n‖ =
        ‖LSeries.term coefficient (b : ℂ) n‖ := by
      by_cases hh : n = 0
      · simp [LSeries.term,hh]
      have hp := Nat.pos_of_ne_zero hh
      rw [LSeries.term,LSeries.term,if_neg hh,if_neg hh,norm_div,norm_div,
        norm_natCast_cpow_of_pos hp,norm_natCast_cpow_of_pos hp,point_re,ofReal_re]
    rw [hn]
    unfold B C
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hh : HasSum (fun n => ∫ t : ℝ, component L v b n t) (vertical L v b) := by
    apply hasSum_integral_of_dominated_convergence (F := component L v b)
      (fun n t => B n * Real.exp (-v*t^2)) (fun n => (hc n).aestronglyMeasurable)
    · exact fun n => Eventually.of_forall fun t => (hbound n t).le
    · exact Eventually.of_forall fun t => hsum.mul_right _
    · simp_rw [tsum_mul_right]
      exact (integrable_exp_neg_mul_sq hv).const_mul _
    · apply Eventually.of_forall
      intro t
      have hs : LSeriesSummable coefficient (point b t) :=
        ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hb)
      exact hs.hasSum.mul_right _
  simpa only [component_integral _ _ hv, ofReal_re] using hasSum_re hh

def center (p r : ℕ) := Real.log r + 1 / (p : ℝ)
def variance (p : ℕ) := 1 / (8 * (p : ℝ)^2)

theorem mass_identity {p : ℕ} (hp : 0 < p) (r n : ℕ) :
    mass (center p r) (variance p) n - mass (center p r) (4*variance p) n / 4 =
      Λ n / n * bump (p * (Real.log n - Real.log r) - 1) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let u := p * (Real.log n - Real.log r) - 1
  have h1 : -(center p r - Real.log n)^2 / (4*variance p) = -2*u^2 := by
    unfold center variance u
    field_simp
    ring
  have h2 : -(center p r - Real.log n)^2 / (4*(4*variance p)) = -(u^2)/2 := by
    unfold center variance u
    field_simp
    ring
  rw [mass,mass,h1,h2,bump]
  unfold u
  ring

theorem gaussian_identity {p : ℕ} (hp : 0 < p) (r : ℕ) {b : ℝ} (hb : 1 < b) :
    (vertical (center p r) (variance p) b).re -
      (vertical (center p r) (4*variance p) b).re / 2 =
      testSum p r * Real.sqrt (Real.pi / variance p) := by
  have hv : 0 < variance p := by unfold variance; positivity
  have hh : Real.sqrt (Real.pi / (4 * variance p)) = Real.sqrt (Real.pi / variance p) / 2 := by
    rw [show Real.pi / (4 * variance p) = (Real.pi / variance p) / 4 by ring,
      Real.sqrt_div (by positivity)]
    norm_num
  have h1 := integral_as_sum (center p r) hv hb
  have h2 := integral_as_sum (center p r) (mul_pos (by norm_num : (0:ℝ) < 4) hv) hb
  rw [← (h1.sub (h2.div_const 2)).tsum_eq,testSum,← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [hh,← mass_identity hp]
  ring

theorem of_vertical {p r : ℕ} (hp : 37 ≤ p) (hr : r.Prime) (hs : 50^(p^2) ≤ 4*r^2)
    {b : ℝ} (hb : 1 < b)
    (h : 1 ≤ (vertical (center p r) (variance p) b).re -
      (vertical (center p r) (4*variance p) b).re / 2) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r := by
  have hp' : 0 < p := by omega
  rw [gaussian_identity hp' r hb] at h
  have hv : 0 < variance p := by unfold variance; positivity
  have ht := pos_of_mul_pos_left (zero_lt_one.trans_le h) (Real.sqrt_nonneg _)
  apply of_gaussian hp hr hs
  have hu : Real.sqrt (Real.pi / variance p) ≤ 100 * p := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [variance,div_div_eq_mul_div, div_one]
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (p:ℝ))]
  exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu ht.le)

end
end PrimeWindow.Zeta

end

section

open Complex MeasureTheory Filter Set
open scoped ArithmeticFunction Interval

namespace PrimeWindow.Zeta

noncomputable section

theorem series_norm {b : ℝ} (hb : 1 < b) (t : ℝ) :
    ‖LSeries coefficient (point b t)‖ ≤ D b 0 := by
  have hh : Summable (LSeries.term coefficient (point b t)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hb)
  have ht := D_sum hb 0
  simp only [zero_mul,Real.cos_zero,mul_one] at ht
  rw [← ht.tsum_eq]
  apply (norm_tsum_le_tsum_norm hh.norm).trans
  apply Summable.tsum_le_tsum _ hh.norm ht.summable
  intro n
  by_cases hz : n = 0
  · simp [LSeries.term,hz]
  rw [LSeries.term,if_neg hz,norm_div,norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hz),
    point_re, coefficient, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem regular_norm {b : ℝ} (hb : 1 < b) (t : ℝ) :
    ‖regularPart (point b t)‖ ≤ D b 0 + 1/(b-1) := by
  have h := series_norm hb t
  have hz : 1 < (point b t).re := by rwa [point_re]
  change ‖LSeries (fun n => ↑(Λ n)) (point b t)‖ ≤ _ at h
  rw [regularPart_series hz,add_comm] at h
  have hi : b-1 ≤ ‖point b t - 1‖ := by
    simpa only [point_re, sub_re,one_re] using re_le_norm (point b t - 1)
  have hh := norm_le_norm_sub_add (regularPart (point b t)) (-(point b t - 1)⁻¹)
  rw [sub_neg_eq_add,norm_neg,norm_inv,inv_eq_one_div (‖point b t - 1‖)] at hh
  linarith [one_div_le_one_div_of_le (sub_pos.mpr hb) hi]

def error (L v b : ℝ) := ∫ t : ℝ, regularPart (point b t) * weight L v (point b t)

theorem right_integrable {b v : ℝ} (hb : 1 < b) (hv : 0 < v) (L : ℝ) :
    Integrable (fun t : ℝ => regularPart (point b t) * weight L v (point b t)) := by
  have hc : Continuous (fun t : ℝ => regularPart (point b t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hz : 1 < (point b t).re := by rwa [point_re]
    have hp : Continuous (fun u : ℝ => point b u) := by unfold point; fun_prop
    exact (regularPart_diff (zero_lt_one.trans hz) (F_ne hz)).continuousAt.comp
      (f := fun u => point b u) hp.continuousAt
  have hw : Continuous (fun t : ℝ => weight L v (point b t)) := by unfold weight point; fun_prop
  apply ((integrable_exp_neg_mul_sq hv).const_mul ((D b 0 + 1/(b-1)) *
    Real.exp (L*(b-1) + v*(b-1)^2))).mono' (hc.mul hw).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [Pi.mul_apply,norm_mul,weight_norm,mul_assoc,← Real.exp_add]
  rw [show L*(b-1) + v*(b-1)^2 + -v*t^2 = L*(b-1) + v*((b-1)^2-t^2) by ring]
  exact mul_le_mul_of_nonneg_right (regular_norm hb t) (by positivity)

theorem right_tail {b v T : ℝ} (hb : 1 < b) (hv : 0 < v) (hT : 0 ≤ T) (L : ℝ) :
    ‖error L v b - integralError L v b T‖ ≤
      (D b 0 + 1/(b-1)) * Real.exp (L*(b-1) + v*(b-1)^2 - v*T^2/2) *
        Real.sqrt (Real.pi/(v/2)) := by
  let C := D b 0 + 1/(b-1)
  have hC : 0 ≤ C := (norm_nonneg _).trans (regular_norm hb 0)
  let A := L*(b-1) + v*(b-1)^2 - v*T^2/2
  have hg := (integrable_exp_neg_mul_sq (half_pos hv)).const_mul (C*Real.exp A)
  rw [error,integralError,intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc (right_integrable hb hv L),
    add_sub_cancel_left]
  apply (norm_integral_le_of_norm_le (hg.restrict (s := (Ioc (-T) T)ᶜ)) ?_).trans
  · apply (setIntegral_le_integral hg (Eventually.of_forall fun t => by positivity)).trans
    rw [integral_const_mul, integral_gaussian]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with t ht
    have ht' : T^2 ≤ t^2 := by
      rw [mem_compl_iff, mem_Ioc] at ht
      by_cases h : -T < t
      · have ha : T < t := lt_of_not_ge fun hh => ht ⟨h,hh⟩
        nlinarith
      · nlinarith
    rw [norm_mul,weight_norm, mul_assoc,← Real.exp_add]
    apply mul_le_mul (regular_norm hb t) _ (by positivity) hC
    rw [Real.exp_le_exp]
    unfold A
    linarith [mul_le_mul_of_nonneg_left ht' hv.le]

theorem weight_integral (L b : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ t : ℝ, weight L v (point b t)) =
      ofReal (Real.exp (-L^2 / (4*v)) * Real.sqrt (Real.pi / v)) := by
  let c := -(b-1) - L/(2*v)
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have he (t : ℝ) : weight L v (point b t) =
      ofReal (Real.exp (-L^2 / (4*v))) * exp (-v * ((t : ℂ) + c * I)^2) := by
    rw [weight,ofReal_exp,← exp_add]
    congr 1
    unfold c point
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  simp_rw [he]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I
    (b := v) hv,ofReal_mul, Real.sqrt_eq_rpow,ofReal_cpow (by positivity)]
  push_cast
  rfl

def density (L v x : ℝ) := Real.exp (-(L-x)^2/(4*v)) * Real.sqrt (Real.pi/v)
def main (L v : ℝ) := ∫ x : ℝ in Ioi 0, density L v x

theorem vertical_eq {b v : ℝ} (hb : 1 < b) (hv : 0 < v) (L : ℝ) :
    vertical L v b = ofReal (main L v) + error L v b := by
  let f := fun t x : ℝ => weight (L-x) v (point b t)
  have hf : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioi 0))) := by
    have hc : Continuous (Function.uncurry f) := by
      unfold f Function.uncurry weight point
      fun_prop
    apply (integrable_norm_iff hc.aestronglyMeasurable).mp
    have hx := integrableOn_exp_mul_Ioi (show -(b-1) < 0 by linarith) 0
    have he : (fun z : ℝ × ℝ => ‖Function.uncurry f z‖) =
        fun z => (Real.exp (L*(b-1) + v*(b-1)^2) * Real.exp (-v*z.1^2)) *
          Real.exp (-(b-1)*z.2) := by
      funext z
      rw [Function.uncurry, show f z.1 z.2 = weight (L-z.2) v (point b z.1) from rfl,
        weight_norm, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [he]
    exact ((integrable_exp_neg_mul_sq hv).const_mul _).mul_prod hx
  have hpole (t : ℝ) : (∫ x : ℝ in Ioi 0, f t x) =
      (point b t - 1)⁻¹ * weight L v (point b t) := by
    have hh : (-(point b t - 1)).re < 0 := by rw [neg_re,sub_re,point_re,one_re]; linarith
    have he (x : ℝ) : f t x = exp (-(point b t-1)*x) * weight L v (point b t) := by
      unfold f weight
      rw [← exp_add,ofReal_sub]
      ring_nf
    simp_rw [he]
    rw [integral_mul_const,integral_exp_mul_complex_Ioi hh]
    rw [ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq,one_div]
  have he (t : ℝ) : LSeries coefficient (point b t) * weight L v (point b t) =
      (∫ x : ℝ in Ioi 0, f t x) + regularPart (point b t) * weight L v (point b t) := by
    unfold coefficient
    rw [regularPart_series (by simpa using hb),hpole,add_mul]
  unfold vertical
  simp_rw [he]
  have hi : Integrable (fun t => ∫ x in Ioi (0 : ℝ), f t x) := hf.integral_prod_left
  rw [integral_add hi (right_integrable hb hv L),
    integral_integral_swap (f := f) hf]
  have hh (x : ℝ) : (∫ t : ℝ, f t x) = ofReal (density L v x) := weight_integral _ _ hv
  simp_rw [hh]
  exact congrArg (fun w : ℂ => w + error L v b)
    (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0:ℝ))) (f := density L v))

theorem density_total {v : ℝ} (hv : 0 < v) (L : ℝ) :
    Integrable (density L v) ∧ (∫ x : ℝ, density L v x) = 2 * Real.pi := by
  have he : density L v =
      fun x => Real.exp (-(1/(4*v))*(L-x)^2) * Real.sqrt (Real.pi/v) := by
    funext x
    unfold density
    ring_nf
  rw [he]
  constructor
  · exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1/(4*v))).comp_sub_left L).mul_const _
  · rw [integral_mul_const, integral_sub_left_eq_self
        (fun y => Real.exp (-(1/(4*v))*y^2)) volume L, integral_gaussian,
        ← Real.sqrt_mul (by positivity),show Real.pi / (1 / (4 * v)) * (Real.pi/v) =
        (2*Real.pi)^2 by field_simp; ring,Real.sqrt_sq (by positivity)]

theorem main_term {L v : ℝ} (hv : 0 < v) (hL : 0 ≤ L) (hLv : 8*v ≤ L^2) :
    Real.pi ≤ main L v - main L (4*v) / 2 := by
  have h4 : 0 < 4*v := by positivity
  have hm (x : ℝ) (hx : x ≤ 0) : density L v x ≤ density L (4*v) x / 2 := by
    have hh : Real.sqrt (Real.pi / (4 * v)) = Real.sqrt (Real.pi / v) / 2 := by
      rw [show Real.pi / (4*v) = (Real.pi/v)/4 by ring, Real.sqrt_div (by positivity)]
      norm_num
    have h1 : Real.log 4 < 1.5 := by
      rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have he : Real.exp (-(L-x)^2/(4*v)) * 4 ≤ Real.exp (-(L-x)^2/(4*(4*v))) := by
      conv_lhs => rhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<4)]
      rw [← Real.exp_add,Real.exp_le_exp]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1.le hv.le]
    rw [density,density,hh]
    linarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (Real.pi/v))]
  have h := density_total hv L
  have h' := density_total h4 L
  have hhi := integral_add_compl (s := Ioi 0) measurableSet_Ioi h.1
  have hhi' := integral_add_compl (s := Ioi 0) measurableSet_Ioi h'.1
  rw [h.2,compl_Ioi] at hhi
  rw [h'.2,compl_Ioi] at hhi'
  have hu : (∫ x : ℝ in Iic 0, density L v x) ≤ (∫ x : ℝ in Iic 0, density L (4*v) x)/2 := by
    rw [← integral_div]
    exact integral_mono_ae h.1.restrict (h'.1.div_const _).restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx using hm x hx)
  unfold main
  linarith

/-- Explicit contribution of the shifted rectangle and the two tails. -/
def cost (L v a b T X : ℝ) :=
    80001 * X^2 * Real.exp (L*(a-1) + v*(a-1)^2) * (2*T) +
    2 * (80001 * X^2 * Real.exp (L*(b-1) + v*(1-T^2))) * (b-a) +
    (D b 0 + 1/(b-1)) * Real.exp (L*(b-1) + v*(b-1)^2 - v*T^2/2) *
        Real.sqrt (Real.pi/(v/2))

theorem error_bound {X L v a b T : ℝ} (hX : 11 ≤ X)
    (hu : Real.log (4*T + 8) + 13 ≤ X)
    (hT : 0 ≤ T) (hl : 1 - 1/(400*X) ≤ a) (hr : b ≤ 1 + 1/(40*X))
    (hab : a ≤ b) (hb : 1 < b) (hL : 0 ≤ L) (hv : 0 < v) :
    ‖error L v b‖ ≤ cost L v a b T X := by
  have h1 := shift hX hu hT hl hr hab hL hv.le
  have h2 := right_tail hb hv hT L
  unfold cost
  exact (norm_le_norm_sub_add (error L v b) (integralError L v b T)).trans
    ((add_le_add h2 h1).trans_eq (add_comm _ _))

theorem of_errors {p r : ℕ} (hp : 37 ≤ p) (hr : r.Prime) (hs : 50^(p^2) ≤ 4*r^2)
    {b : ℝ} (hb : 1 < b)
    (he : ‖error (center p r) (variance p) b‖ +
          ‖error (center p r) (4*variance p) b‖/2 ≤ 2) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hv : 0 < variance p := by unfold variance; positivity
  have h4 : 0 < 4*variance p := by positivity
  have hL : 1/(p : ℝ) ≤ center p r := by unfold center; linarith [Real.log_natCast_nonneg r]
  have hL0 : 0 ≤ center p r := by exact le_trans (by positivity) hL
  have hLV : 8*variance p ≤ (center p r)^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hL 2)
    unfold variance
    field_simp
    norm_num
  apply of_vertical hp hr hs hb
  rw [vertical_eq hb hv,vertical_eq hb h4,add_re,ofReal_re,add_re,ofReal_re]
  have h1 := (neg_le_abs _).trans (abs_re_le_norm (error (center p r) (variance p) b))
  have h2 := re_le_norm (error (center p r) (4*variance p) b)
  linarith only [main_term hv hL0 hLV, Real.pi_gt_three,h1,h2,he]

end
end PrimeWindow.Zeta

end

section

namespace PrimeWindow.Zeta
open Real
noncomputable section

variable {Y v : ℝ}

theorem log_size (hy : 540 ≤ Y) : Real.log Y ≤ Y/540 + 5.3 := by
  have hp : 0 < Y := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < Y/540 by positivity)
  rw [Real.log_div hp.ne' (by norm_num),show (540 : ℝ) = (2^2 * 3^3)*5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]

theorem height (hy : 540 ≤ Y) :
    Real.log (4*(Y^2/20)+8) + 13 ≤ Y/22 := by
  have hp : 0 < Y := by linarith
  have h := Real.log_le_log (by positivity)
    (show 4*(Y^2/20)+8 ≤ Y^2/4 by nlinarith)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow,
    show (4 : ℝ) = 2^2 by norm_num,Real.log_pow] at h
  push_cast at h
  linarith [log_size hy,Real.log_two_gt_d9]

theorem dominates (hy : 540 ≤ Y) :
    25 * Y^4 * Real.exp (1-11*Y/200) ≤ 1 := by
  have hp : 0 < Y := by linarith
  rw [← Real.log_le_log_iff (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (25 : ℝ) = 5^2 by norm_num,Real.log_pow,Real.log_one]
  push_cast
  linarith [log_size hy,Real.log_five_lt_d9]

theorem D_real_bound (hy : 540 ≤ Y) :
    D (1+1/Y^2) 0 + 1/((1+1/Y^2)-1) ≤ 3*Y^2 := by
  have hp : 0 < Y := by linarith
  have hh : Params (point (1+1/Y^2) 0) (Y^2/40) := by
    constructor
    · nlinarith
    · rw [point_re,add_sub_cancel_left]
      field_simp
    · rw [point_im,abs_zero,zero_add]
      nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have hd : D (1+1/Y^2) 0 ≤ 43.5 * (Y^2/40) := D_pole hh
  rw [add_sub_cancel_left, one_div_one_div]
  nlinarith

def leftLine (Y : ℝ) := 1 - 11/(200*Y)
def rightLine (Y : ℝ) := 1 + 1/Y^2

theorem line_facts (hy : 540 ≤ Y) :
    1 - 1/(400*(Y/22)) ≤ leftLine Y ∧
    rightLine Y ≤ 1 + 1/(40*(Y/22)) ∧
    leftLine Y ≤ rightLine Y ∧ 1 < rightLine Y ∧ rightLine Y - leftLine Y ≤ 1 := by
  have hp : 0 < Y := by linarith
  unfold leftLine rightLine
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply le_of_eq
    field_simp
    ring
  · gcongr
    nlinarith
  · linarith [show 0 < 11/(200*Y) by positivity,show 0 < 1/Y^2 by positivity]
  · simp only [lt_add_iff_pos_right]
    positivity
  · field_simp
    nlinarith

theorem exponents (hy : 540 ≤ Y) (hv1 : v ≤ 1) (hvy : 1 ≤ 8*v*Y^2) :
    Y^2*(leftLine Y-1) + v*(leftLine Y-1)^2 ≤ 1-11*Y/200 ∧
    Y^2*(rightLine Y-1) + v*(1-(Y^2/20)^2) ≤ 1-11*Y/200 ∧
    Y^2*(rightLine Y-1) + v*(rightLine Y-1)^2 - v*(Y^2/20)^2/2 ≤ 1-11*Y/200 := by
  have hp : 0 < Y := by linarith
  have ha : Y^2*(leftLine Y-1) = -11*Y/200 := by
    unfold leftLine
    field_simp
    ring
  have hb : Y^2*(rightLine Y-1) = 1 := by
    rw [rightLine,add_sub_cancel_left,mul_div_cancel₀ _ (by positivity)]
  have ⟨_,_,hab,hb1,hd⟩ := line_facts hy
  have ha1 : leftLine Y ≤ 1 := by unfold leftLine; exact sub_le_self _ (by positivity)
  have h1 : v*(leftLine Y-1)^2 ≤ 1 :=
    mul_le_one₀ hv1 (sq_nonneg _) (by nlinarith)
  have h2 : v*(rightLine Y-1)^2 ≤ 1 :=
    mul_le_one₀ hv1 (sq_nonneg _) (by nlinarith)
  have h3 : 1 + 11*Y/200 ≤ v*(Y^2/20)^2/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hvy (sq_nonneg Y),
      mul_le_mul_of_nonneg_right hy hp.le, hy]
  rw [ha,hb]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem sqrt_factor (hy : 540 ≤ Y) (hv : 0 < v) (hvy : 1 ≤ 8*v*Y^2) :
    Real.sqrt (Real.pi/(v/2)) ≤ 8*Y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.pi_lt_four]

theorem cost_le_one (hy : 540 ≤ Y) (hv : 0 < v) (hv1 : v ≤ 1) (hvy : 1 ≤ 8*v*Y^2) :
    cost (Y^2) v (leftLine Y) (rightLine Y) (Y^2/20) (Y/22) ≤ 1 := by
  have hp : 0 < Y := by linarith
  have ⟨_,_,hab,_,hd⟩ := line_facts hy
  have hn := sub_nonneg.mpr hab
  have ⟨h1,h2,h3⟩ := exponents hy hv1 hvy
  let E := Real.exp (1-11*Y/200)
  have he : 0 < E := Real.exp_pos _
  have ha := Real.exp_le_exp.mpr h1
  have hb := Real.exp_le_exp.mpr h2
  have hc := Real.exp_le_exp.mpr h3
  have hs := sqrt_factor hy hv hvy
  have hm : D (rightLine Y) 0 + 1/(rightLine Y-1) ≤ 3*Y^2 := D_real_bound hy
  unfold cost
  calc
    _ ≤ 80001 * (Y/22)^2 * E * (2*(Y^2/20)) +
        2 * (80001 * (Y/22)^2 * E) * 1 + 3*Y^2 * E * (8*Y) := by
      gcongr
    _ ≤ 25 * Y^4 * E := by
      have hh : 1 ≤ Y^2 := by nlinarith
      have ht : 24*Y^3 ≤ Y^4 := by
        linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ Y^3 by positivity),
          show 0 ≤ Y^3 by positivity]
      have hu : 400*Y^2 ≤ Y^4 := by
        nlinarith only [mul_le_mul_of_nonneg_right (by nlinarith : 400 ≤ Y^2) (sq_nonneg Y)]
      linarith only [mul_le_mul_of_nonneg_right ht he.le,mul_le_mul_of_nonneg_right hu he.le,
        mul_nonneg (show 0 ≤ Y^4 by positivity) he.le]
    _ ≤ 1 := dominates hy

theorem large_error (hy : 540 ≤ Y) (hv : 0 < v) (hv1 : v ≤ 1) (hvy : 1 ≤ 8*v*Y^2) :
    ‖error (Y^2) v (rightLine Y)‖ ≤ 1 := by
  obtain ⟨hl,hr,hab,hb,_⟩ := line_facts hy
  exact (error_bound (by linarith : 11 ≤ Y/22) (height hy) (by positivity)
    hl hr hab hb (sq_nonneg Y) hv).trans (cost_le_one hy hv hv1 hvy)

theorem large_window {p r : ℕ} (hp : 37 ≤ p) (hr : r.Prime)
    (hs : 50^(p^2) ≤ 4*r^2) (hl : 291600 ≤ Real.log r) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r := by
  let y := Real.sqrt (center p r)
  have h37 : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : Real.log r ≤ center p r := by unfold center; exact le_add_of_nonneg_right (by positivity)
  have hy : y^2 = center p r := Real.sq_sqrt (by linarith)
  have h540 : 540 ≤ y := by nlinarith [Real.sqrt_nonneg (center p r)]
  have h2 : (p:ℝ)^2 ≤ y^2 := by nlinarith [scale (by omega : 5 ≤ p) hr hs]
  have h3 : (0:ℝ) < p := by linarith
  have hv : 0 < variance p := by unfold variance; positivity
  have hv1 : 4*variance p ≤ 1 := by
    unfold variance
    field_simp
    nlinarith
  have hvy : 1 ≤ 8*variance p*y^2 := by
    unfold variance
    field_simp
    linarith
  have hu := large_error h540 hv (by linarith) hvy
  have hu' := large_error h540 (show 0 < 4*variance p by positivity) hv1 (by linarith)
  rw [hy] at hu hu'
  exact of_errors hp hr hs (line_facts h540).2.2.2.1 (by linarith)

end
end PrimeWindow.Zeta

end

section

open Real

namespace PrimeWindow

/-- At p ≥ 37 the fixed cost log 2 is less than 0.001 p². -/
lemma scale_large {p r : ℕ} (hp : 37 ≤ p) (hr : r.Prime) (hs : 50^(p^2) ≤ 4*r^2) :
    1.955 * (p:ℝ)^2 ≤ log r := by
  have h : (50:ℝ)^(p^2) ≤ 4*(r:ℝ)^2 := by exact_mod_cast hs
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have h' := log_le_log (by positivity) h
  rw [log_pow, log_mul (by norm_num) (by positivity), log_pow,
    show (50:ℝ) = 2 * 5^2 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, show (4:ℝ) = 2^2 by norm_num, log_pow] at h'
  push_cast at h'
  have h37 : (37:ℝ) ≤ p := by exact_mod_cast hp
  have h50 : 3.912 ≤ log 2 + 2 * log 5 := by linarith [log_two_gt_d9, log_five_gt_d9]
  nlinarith only [h', h37, log_two_lt_d9, mul_le_mul_of_nonneg_left h50 (sq_nonneg (p:ℝ))]

def Hit (p r : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ r < q ∧ 10*(p-1)*q ≤ (10*(p-1)+23)*r

theorem from_387 {p r : ℕ} (hp : 387 ≤ p) (hr : r.Prime)
    (hs : 50^(p^2) ≤ 4*r^2) : Hit p r := by
  have h : (387 : ℝ) ≤ p := by exact_mod_cast hp
  apply Zeta.large_window (by omega) hr hs
  nlinarith [scale_large (by omega : 37 ≤ p) hr hs]

/-- Exact remaining range. The upper bound on p uses primality. -/
def Middle : Prop :=
  ∀ p r : ℕ, p.Prime → 37 ≤ p → p ≤ 383 → r.Prime →
    50^(p^2) ≤ 4*r^2 → 1.955 * (p:ℝ)^2 ≤ log r → log r < 291600 → Hit p r

theorem outside_middle {p r : ℕ} (hpr : p.Prime) (hp : 5 ≤ p) (hr : r.Prime)
    (hs : 50^(p^2) ≤ 4*r^2) (hout : p < 37 ∨ 383 < p ∨ 291600 ≤ log r) : Hit p r := by
  by_cases h : p < 37
  · have h31 : p ≤ 31 := by
      by_contra! h'
      interval_cases p <;> exact absurd hpr (by decide +kernel)
    exact through_31 hpr hp h31 hr hs
  rcases hout.resolve_left h with hg | hg
  · have h387 : 387 ≤ p := by
      by_contra! h'
      interval_cases p <;> exact absurd hpr (by decide +kernel)
    exact from_387 h387 hr hs
  exact Zeta.large_window (by omega) hr hs hg

theorem middle_iff : OMA.R_oeis_a182750_R2.H2 ↔ Middle := by
  constructor
  · intro h p r hp h37 _ hr hs _ _
    exact h p r hp (by omega) hr hs
  intro hm p r hp h5 hr hs
  by_cases hout : p < 37 ∨ 383 < p ∨ 291600 ≤ log r
  · exact outside_middle hp h5 hr hs hout
  push Not at hout
  exact hm p r hp hout.1 hout.2.1 hr hs (scale_large hout.1 hr hs) hout.2.2

end PrimeWindow

end

/-! Compare real logarithmic derivatives at points on opposite sides of a
strip containing all zeros. Removing one zero decreases the logarithmic
growth allowance on a large disk. Once the smaller disk is zero-free,
Schwarz's lemma controls the difference there. Letting the radius grow
eliminates this last error for functions of subquadratic logarithmic growth. -/

section

open Complex Set Metric Filter Topology

noncomputable section
namespace PrimeWindow.Zeta

variable {f : ℂ → ℂ} {w a z : ℂ} {M R : ℝ}

def StripZeros (f : ℂ → ℂ) (w : ℂ) : Prop :=
  ∀ a, f a = 0 → w.re < a.re ∧ a.re < 0

def Growth (f : ℂ → ℂ) (R M : ℝ) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ ‖f 0‖ * Real.exp M

lemma strip_right (h : StripZeros f w) : f 0 ≠ 0 :=
  fun he => (lt_irrefl _ (h 0 he).2)

lemma strip_left (h : StripZeros f w) : f w ≠ 0 :=
  fun he => (lt_irrefl _ (h w he).1)

lemma slope_d (hf : Differentiable ℂ f) (a : ℂ) : Differentiable ℂ (dslope f a) :=
  differentiableOn_univ.mp ((differentiableOn_dslope (univ_mem : univ ∈ 𝓝 a)).mpr
    hf.differentiableOn)

lemma slope_z (ha : f a = 0) (h : StripZeros f w) : StripZeros (dslope f a) w := by
  intro b hb
  by_cases he : b = a
  · exact he.symm ▸ h a ha
  rw [dslope_of_ne _ he,slope_def_field,ha,sub_zero] at hb
  exact h b ((div_eq_zero_iff.mp hb).resolve_right (sub_ne_zero.mpr he))

lemma slope_log (ha : f a = 0) (hf : Differentiable ℂ f) (hz : f z ≠ 0) :
    logDeriv (dslope f a) z = logDeriv f z - (z-a)⁻¹ := by
  have he : z ≠ a := fun h => hz (h.symm ▸ ha)
  have he' : dslope f a =ᶠ[𝓝 z] fun u => f u / (u-a) := by
    filter_upwards [isOpen_ne.mem_nhds he] with u hu
    rw [dslope_of_ne _ hu,slope_def_field,ha,sub_zero]
  have hg : logDeriv (dslope f a) z = logDeriv (fun u => f u / (u-a)) z :=
    congrArg₂ (· / ·) he'.deriv_eq he'.eq_of_nhds
  rw [hg, logDeriv_div (g := fun u => u-a) z hz (sub_ne_zero.mpr he) (hf z) (differentiableAt_id.sub_const _),
    logDeriv_apply (fun u => u-a), ((hasDerivAt_id' z).sub_const a).deriv, one_div]

lemma slope_growth (hf : Differentiable ℂ f) (h : StripZeros f w) (hg : Growth f R M)
    (ha : f a = 0) (har : ‖a‖ < R/3) :
    Growth (dslope f a) R (M - Real.log 2) := by
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr (by rintro rfl; exact strip_right h ha)
  intro z hz
  rw [← closure_ball _ (by linarith : R ≠ 0)] at hz
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (slope_d hf a).differentiableOn.diffContOnCl _ hz
  intro y hy
  rw [frontier_ball _ (by linarith : R ≠ 0),mem_sphere,dist_zero_right] at hy
  have hd : 2*‖a‖ ≤ ‖y-a‖ := by linarith [norm_le_norm_sub_add y a]
  rw [dslope_of_ne _ (show y ≠ a by rintro rfl; linarith),slope_def_field,ha,sub_zero,
    dslope_of_ne _ (show (0:ℂ) ≠ a by rintro rfl; simp at hp),slope_def_field,ha,
    sub_zero,zero_sub,norm_div,norm_div,norm_neg, Real.exp_sub,Real.exp_log (by norm_num)]
  apply le_trans (div_le_div_of_nonneg_right (hg y (mem_closedBall_zero_iff.mpr hy.le))
    (norm_nonneg _))
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2*‖a‖) hd).trans_eq
  ring

lemma far_bound (hf : Differentiable ℂ f) (h : StripZeros f w)
    (hg : Growth f R M) (hw : ‖w‖ < R/6) (hm : 0 < M)
    (hn : ∀ a ∈ ball (0 : ℂ) (R/3), f a ≠ 0) :
    (logDeriv f w).re - (logDeriv f 0).re ≤ 1200*M/R^2 * ‖w‖ := by
  have hr : 0 < R := by linarith [norm_nonneg w]
  have h1 : ball (0 : ℂ) (R/6) ⊆ ball 0 (R/3) := ball_subset_ball (by linarith)
  have hd : DifferentiableOn ℂ (logDeriv f) (ball 0 (R/6)) :=
    (hf.differentiableOn.deriv isOpen_ball).div hf.differentiableOn (fun z hz => hn z (h1 hz))
  have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) (R/6)) : ‖logDeriv f z‖ ≤ 96*M/R := by
    apply le_trans (Disk.interior_bound (by positivity) hf.differentiableOn hn
      (fun u hu => hg u (mem_closedBall_zero_iff.mpr
        (by linarith [mem_ball_zero_iff.mp hu]))) (M := M) ?_ hm (ρ := R/12) (by positivity)
        (by linarith [mem_ball_zero_iff.mp hz]))
    · exact le_of_eq (by field_simp; norm_num)
    · rw [Real.log_mul (norm_ne_zero_iff.mpr (strip_right h)) (by positivity),Real.log_exp]
      linarith
  have hm' : MapsTo (logDeriv f) (ball 0 (R/6)) (closedBall (logDeriv f 0) (200*M/R)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hb z hz) (hb 0 (mem_ball_self (by positivity)))).trans
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  have hh := dist_le_div_mul_dist_of_mapsTo_ball hd hm' (mem_ball_zero_iff.mpr hw)
  rw [dist_eq_norm,dist_zero_right,show 200*M/R/(R/6) = 1200*M/R^2 by ring] at hh
  simpa only [sub_re] using (re_le_norm _).trans hh

theorem compare_aux (hf : Differentiable ℂ f) (h : StripZeros f w)
    (hg : Growth f R M) (hw : ‖w‖ < R/6) (n : ℕ) (hn : M < n * Real.log 2) :
    (logDeriv f w).re - (logDeriv f 0).re ≤ 1200*(M+1)/R^2 * ‖w‖ := by
  induction n generalizing f M with
  | zero =>
    have hh := hg 0 (mem_closedBall_self (by linarith [norm_nonneg w]))
    have hm := (le_mul_iff_one_le_right (norm_pos_iff.mpr (strip_right h))).mp hh
    norm_num at hn
    linarith [Real.exp_lt_one_iff.mpr hn]
  | succ n ih =>
    have hh := hg 0 (mem_closedBall_self (by linarith [norm_nonneg w]))
    have hm := Real.one_le_exp_iff.mp
      ((le_mul_iff_one_le_right (norm_pos_iff.mpr (strip_right h))).mp hh)
    by_cases hz : ∀ a ∈ ball (0 : ℂ) (R/3), f a ≠ 0
    · exact far_bound hf h (M := M+1) (fun z hu => (hg z hu).trans
        (by gcongr; linarith)) hw (by linarith) hz
    push Not at hz
    obtain ⟨a,ha,he⟩ := hz
    have hu := ih (slope_d hf a) (slope_z he h)
      (slope_growth hf h hg he (mem_ball_zero_iff.mp ha)) (by push_cast at hn; linarith)
    rw [slope_log he hf (strip_left h),slope_log he hf (strip_right h),sub_re,sub_re] at hu
    have hl : (w-a)⁻¹.re ≤ 0 := by
      rw [inv_re,sub_re]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(h a he).1]) (normSq_nonneg _)
    have hr : 0 ≤ ((0:ℂ)-a)⁻¹.re := by
      rw [inv_re,sub_re,zero_re]
      exact div_nonneg (by linarith [(h a he).2]) (normSq_nonneg _)
    apply le_trans _ (show 1200*(M-Real.log 2+1)/R^2 * ‖w‖ ≤ 1200*(M+1)/R^2 * ‖w‖ by
      gcongr; linarith [Real.log_two_gt_d9])
    linarith

def Mild (f : ℂ → ℂ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) ((n:ℝ)^2), ‖f z‖ ≤ Real.exp (100*(n:ℝ)^3)

lemma slope_mild (hf : Differentiable ℂ f) (hm : Mild f) (ha : f a = 0) :
    Mild (dslope f a) := by
  unfold Mild at *
  filter_upwards [hm, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (‖a‖+2))]
    with n hn hh
  have hr : ‖a‖+1 ≤ (n:ℝ)^2 := by nlinarith [norm_nonneg a]
  intro z hz
  have hp : (n:ℝ)^2 ≠ 0 := by linarith [norm_nonneg a]
  rw [← closure_ball _ hp] at hz
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (slope_d hf a).differentiableOn.diffContOnCl _ hz
  intro y hy
  rw [frontier_ball _ hp,mem_sphere,dist_zero_right] at hy
  have hd : 1 ≤ ‖y-a‖ := by linarith [norm_le_norm_sub_add y a]
  rw [dslope_of_ne _ (show y ≠ a by rintro rfl; linarith),slope_def_field,ha,sub_zero,norm_div]
  exact (div_le_self (norm_nonneg _) hd).trans (hn y (mem_closedBall_zero_iff.mpr hy.le))

theorem compare_entire (hf : Differentiable ℂ f) (h : StripZeros f w) (hm : Mild f) :
    (logDeriv f w).re ≤ (logDeriv f 0).re := by
  by_contra! he
  let d := (logDeriv f w).re - (logDeriv f 0).re
  have hd : 0 < d := sub_pos.mpr he
  unfold Mild at hm
  obtain ⟨n, hn, hn1, hn2, hn3, hn4⟩ := (hm.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (6*‖w‖))).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-Real.log ‖f 0‖))).and
     (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (130000*‖w‖/d))))))).exists
  have hn0 : 0 < (n:ℝ) := by linarith
  have h3 : (n:ℝ) ≤ (n:ℝ)^3 := le_self_pow₀ hn1.le (by decide)
  have hg : Growth f ((n:ℝ)^2) (101*(n:ℝ)^3) := by
    intro z hz
    apply (hn z hz).trans
    conv_rhs => lhs; rw [← Real.exp_log (norm_pos_iff.mpr (strip_right h))]
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (101*(n:ℝ)^3 / Real.log 2)
  have hc := compare_aux hf h hg (by nlinarith) k
    ((div_lt_iff₀ (by linarith [Real.log_two_gt_d9])).mp hk)
  change d ≤ _ at hc
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hc
  rw [div_lt_iff₀ hd] at hn4
  linarith only [hc, mul_lt_mul_of_pos_right hn4 (show 0 < (n:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right (show 1200*(101*(n:ℝ)^3+1) ≤ 130000*(n:ℝ)^3 by linarith)
      (norm_nonneg w)]

end PrimeWindow.Zeta
end

end

/-! Apply the comparison to ξ(s) = s(s-1)Λ(s). For a hypothetical zero,
first divide out that zero and its reflection. Symmetry then gives
the full reciprocal-distance contribution at the right-hand point. -/

section

open Complex Set Metric Filter Topology

noncomputable section
namespace PrimeWindow.Zeta

open MeasureTheory

def xi (s : ℂ) := s * (s-1) * completedRiemannZeta₀ s + 1

lemma xi_diff : Differentiable ℂ xi := by
  unfold xi
  exact (differentiable_id.mul (differentiable_id.sub_const _)
    |>.mul differentiable_completedZeta₀).add_const _

lemma xi_reflect (s : ℂ) : xi (1-s) = xi s := by
  rw [xi,xi,completedRiemannZeta₀_one_sub]
  ring

variable {s : ℂ}

lemma xi_factor (hs : 0 < s.re) (hne : s ≠ 1) :
    xi s = (s-1) * riemannZeta s *
    ((Real.pi : ℂ)^(-s/2)) * Gamma (s/2+1) * 2 := by
  have hn : s ≠ 0 := by rintro rfl; simp at hs
  have hg : Gamma (s/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [hs])
  have hp : (Real.pi : ℂ)^(-s/2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast Real.pi_ne_zero))
  rw [xi,riemannZeta_eq_completedRiemannZeta₀ hn, Gamma_add_one _ (by simp [hn])]
  field_simp [sub_ne_zero.mpr hne.symm]
  ring

lemma xi_ne (hs : 1 < s.re) : xi s ≠ 0 := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [xi_factor (by linarith) hn]
  have hp : (Real.pi : ℂ)^(-s/2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast Real.pi_ne_zero))
  have hg : Gamma (s/2+1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn)
    (riemannZeta_ne_zero_of_one_le_re hs.le)) hp) hg) (by norm_num)

lemma gamma_abs (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs,GammaIntegral,Real.Gamma_eq_integral hs]
  apply norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re]

lemma factorial_exp {n : ℕ} (hn : 4 ≤ (n:ℝ)) :
    ((2*n^2).factorial : ℝ) ≤ Real.exp (6*(n:ℝ)^3) := by
  have h0 : 0 < (n:ℝ) := by linarith
  have h1 : 0 < ((2*n^2:ℕ):ℝ) := by push_cast; positivity
  apply le_trans (b := (((2*n^2)^(2*n^2):ℕ):ℝ)) (Nat.cast_le.mpr (Nat.factorial_le_pow (2*n^2)))
  rw [Nat.cast_pow,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_exp]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  have hh : Real.log 2 + 2*Real.log n ≤ 3*n := by
    linarith [Real.log_two_lt_d9,Real.log_le_sub_one_of_pos h0]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ))]

lemma gamma_exp {n : ℕ} (hn : 4 ≤ (n:ℝ)) (hs : 1/2 ≤ s.re) (hu : ‖s‖ ≤ 3*(n:ℝ)^2) :
    ‖Gamma (s/2+1)‖ ≤ Real.exp (6*(n:ℝ)^3) := by
  have hr : (s/2+1).re = s.re/2+1 := by simp
  have hp : 1 ≤ (s/2+1).re := by linarith
  apply le_trans (gamma_abs (by linarith))
  apply le_trans _ (factorial_exp hn)
  rw [← Real.Gamma_nat_eq_factorial]
  have hh : (s/2+1).re+1 ≤ ((2*n^2:ℕ):ℝ)+1 := by
    push_cast
    nlinarith [re_le_norm s]
  apply le_trans _ (Real.Gamma_strictMonoOn_Ici.monotoneOn
    (show (s/2+1).re+1 ∈ Ici 2 by rw [mem_Ici]; linarith)
    (show ((2*n^2:ℕ):ℝ)+1 ∈ Ici 2 by rw [mem_Ici]; linarith) hh)
  rw [Real.Gamma_add_one (by linarith)]
  exact le_mul_of_one_le_left (Real.Gamma_pos_of_pos (by linarith)).le hp

lemma xi_exp {n : ℕ} (hn : 4 ≤ (n:ℝ)) (hs : 1/2 ≤ s.re) (hu : ‖s‖ ≤ 3*(n:ℝ)^2) :
    ‖xi s‖ ≤ Real.exp (100*(n:ℝ)^3) := by
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have h3 : (n:ℝ)^2 ≤ (n:ℝ)^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  by_cases he : s = 1
  · subst s
    simp only [xi,sub_self,mul_zero,zero_mul,zero_add,norm_one]
    exact Real.one_le_exp_iff.mpr (by positivity)
  have hp : 0 < s.re := by linarith
  have hf : ‖F s‖ ≤ 10*(n:ℝ)^2 := by
    have h : ‖s-1‖ / s.re ≤ 2*‖s-1‖ := by
      rw [div_le_iff₀ hp]
      nlinarith [norm_nonneg (s-1)]
    nlinarith [F_small hp,norm_le_norm_sub_add (F s) 1,norm_sub_le s 1,norm_one (α := ℂ)]
  have hpi : ‖(Real.pi : ℂ)^(-s/2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have h1 : ‖s‖ ≤ Real.exp (40*(n:ℝ)^3) := by linarith [Real.add_one_le_exp (40*(n:ℝ)^3),sq_nonneg (n:ℝ)]
  have h2 : ‖F s‖ ≤ Real.exp (40*(n:ℝ)^3) := by linarith [Real.add_one_le_exp (40*(n:ℝ)^3),sq_nonneg (n:ℝ)]
  have h4 : (2:ℝ) ≤ Real.exp (14*(n:ℝ)^3) := by nlinarith [Real.add_one_le_exp (14*(n:ℝ)^3)]
  rw [xi_factor hp he, F_eq hp he,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  apply le_trans (b := Real.exp (40*(n:ℝ)^3)*Real.exp (40*(n:ℝ)^3)*1*
      Real.exp (6*(n:ℝ)^3)*Real.exp (14*(n:ℝ)^3))
  · have := gamma_exp hn hs hu
    gcongr
  · rw [mul_one,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith

def shifted (s z : ℂ) := xi (s+z)

lemma shift_mild (s : ℂ) : Mild (shifted s) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖s‖)] with n hn hs
  intro z hz
  have hu : ‖s+z‖ ≤ 2*(n:ℝ)^2 := by nlinarith [mem_closedBall_zero_iff.mp hz,norm_add_le s z]
  unfold shifted
  rcases le_total (1/2) (s+z).re with h|h
  · exact xi_exp hn h (by linarith [sq_nonneg (n:ℝ)])
  rw [← xi_reflect]
  exact xi_exp hn (by rw [sub_re,one_re];linarith)
    (by nlinarith [norm_sub_le (1:ℂ) (s+z),norm_one (α := ℂ)])

lemma shift_diff (s : ℂ) : Differentiable ℂ (shifted s) :=
  xi_diff.comp (differentiable_const _ |>.add differentiable_id)

lemma shift_strip (hs : 1 < s.re) : StripZeros (shifted s) (1-2*s) := by
  intro a ha
  have hh : (s+a).re ≤ 1 := le_of_not_gt (fun h => xi_ne h ha)
  have hl : (1-(s+a)).re ≤ 1 := le_of_not_gt (fun h => xi_ne h (by rw [xi_reflect]; exact ha))
  simp only [sub_re,one_re,add_re,mul_re,re_ofNat,im_ofNat] at *
  constructor <;> linarith

lemma shift_log (s z : ℂ) : logDeriv (shifted s) z = logDeriv xi (s+z) := by
  change logDeriv (xi ∘ fun u => s+u) z = _
  rw [logDeriv_comp (xi_diff _) ((hasDerivAt_id' z).const_add s).differentiableAt,
    ((hasDerivAt_id' z).const_add s).deriv,mul_one]

lemma reflected_log (s : ℂ) : logDeriv (shifted s) (1-2*s) = -logDeriv xi s := by
  have he : (xi ∘ fun z => 1-z) = xi := funext xi_reflect
  have hd := logDeriv_comp (xi_diff (1-s)) ((hasDerivAt_id' s).const_sub 1).differentiableAt
  rw [he,((hasDerivAt_id' s).const_sub 1).deriv,mul_neg_one] at hd
  rw [shift_log,show s+(1-2*s) = 1-s by ring,hd,neg_neg]

theorem xi_pos (hs : 1 < s.re) : 0 ≤ (logDeriv xi s).re := by
  have hh := compare_entire (shift_diff s) (shift_strip hs) (shift_mild s)
  rw [reflected_log,shift_log,add_zero,neg_re] at hh
  linarith

theorem xi_cost (hs : 1 < s.re) {d : ℝ} (_hd : 0 < d)
    (hzero : xi (s-d) = 0) (hx : 1/2 < (s-d).re) : d⁻¹ ≤ (logDeriv xi s).re := by
  let a : ℂ := -d
  let w := 1-2*s
  let b := w-a
  have ha : shifted s a = 0 := hzero
  have hb : shifted s b = 0 := by
    unfold shifted b w a
    rw [show s+(1-2*s - -(d:ℂ)) = 1-(s-d) by ring,xi_reflect,hzero]
  have he : b ≠ a := by
    intro he
    have h := congrArg Complex.re he
    simp only [b,a,w,sub_re,one_re,mul_re,re_ofNat,im_ofNat,neg_re,ofReal_re] at h
    rw [sub_re,ofReal_re] at hx
    linarith
  have hb' : dslope (shifted s) a b = 0 := by rw [dslope_of_ne _ he,slope_def_field,hb,ha]; simp
  have hg := shift_diff s
  have hz := shift_strip hs
  have hu := slope_z ha hz
  have hh := compare_entire (slope_d (slope_d hg a) b) (slope_z hb' hu)
    (slope_mild (slope_d hg a) (slope_mild hg (shift_mild s) ha) hb')
  rw [slope_log hb' (slope_d hg a) (strip_left hu),slope_log hb' (slope_d hg a) (strip_right hu),
    slope_log ha hg (strip_left hz),slope_log ha hg (strip_right hz),reflected_log,shift_log,
    add_zero,show 1-2*s-b = a by unfold b w; ring,zero_sub,zero_sub] at hh
  have hn : b⁻¹.re ≤ 0 := by
    rw [inv_re]
    exact div_nonpos_of_nonpos_of_nonneg (hz b hb).2.le (normSq_nonneg _)
  change (-logDeriv xi s - b⁻¹ - a⁻¹).re ≤ (logDeriv xi s - (-a)⁻¹ - (-b)⁻¹).re at hh
  simp only [sub_re,neg_re,a,inv_neg,← ofReal_inv,ofReal_re] at hh
  linarith

end PrimeWindow.Zeta
end

end

/-! Bound the real part of the digamma function using Euler's limit for Γ.
An interpolation estimate on each finite factor has a telescoping error. -/

section

open Complex Set Metric Filter Topology

noncomputable section
namespace PrimeWindow.Zeta

variable {z : ℂ} {h : ℝ}

lemma nz_re (hz : 0 < z.re) : z ≠ 0 := by rintro rfl; simp at hz

lemma gamma_p (hz : 0 < z.re) (n : ℕ) : z ≠ -n := by
  rintro rfl
  simp at hz
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma log_ratio (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    2*(Real.log ‖a‖ - Real.log ‖b‖) * normSq b ≤ normSq a - normSq b := by
  have h1 := normSq_pos.mpr ha
  have h2 := normSq_pos.mpr hb
  have h3 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne',sub_le_iff_le_add] at h3
  have hh : Real.log (normSq a) - Real.log (normSq b) + 1 ≤ normSq a / normSq b := by
    linarith
  rw [le_div_iff₀ h2] at hh
  have he (w : ℂ) : Real.log (normSq w) = 2*Real.log ‖w‖ := by
    rw [normSq_eq_norm_sq,Real.log_pow]; norm_num
  rw [he,he] at hh
  linarith

lemma log_step (hz : 1 < z.re) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    2*((1-h)*Real.log ‖z‖ + h*Real.log ‖z+1‖ - Real.log ‖z+h‖) ≤
      h/(z.re-1) - h/z.re := by
  have hp : 0 < z.re := by linarith
  have ht : z+(h:ℂ) ≠ 0 := nz_re (by simp; linarith)
  have h0 := log_ratio _ _ (nz_re hp) ht
  have h1 := log_ratio _ _ (nz_re (z := z+1) (by simp; linarith)) ht
  have he : (1-h)*(normSq z - normSq (z+h)) + h*(normSq (z+1) - normSq (z+h)) =
      h-h^2 := by simp only [normSq_apply,add_re,add_im,ofReal_re,ofReal_im,one_re,one_im]; ring
  apply le_of_mul_le_mul_right _ (normSq_pos.mpr ht)
  apply le_trans (b := h)
  · linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hh'),
      mul_le_mul_of_nonneg_left h1 hh,he,sq_nonneg h]
  · have hu : (z.re-1)*z.re ≤ normSq (z+h) := by
      simp only [normSq_apply,add_re,add_im,ofReal_re,ofReal_im]
      nlinarith [sq_nonneg z.im]
    have hm := mul_le_mul_of_nonneg_left hu hh
    have hx : 0 < z.re-1 := by linarith
    field_simp
    linarith

def logProd (z : ℂ) (n : ℕ) := ∑ j ∈ Finset.range n, Real.log ‖z+(j:ℂ)‖

lemma log_prod_step (hz : 1 < z.re) (hh : 0 ≤ h) (hh' : h ≤ 1) (n : ℕ) :
    2*((1-h)*logProd z n + h*logProd (z+1) n - logProd (z+h) n) ≤
    h/(z.re-1) - h/(z.re+n-1) := by
  induction n with
  | zero => simp [logProd]
  | succ n ih =>
    have hu := log_step (z := z+n) (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]) hh hh'
    rw [add_right_comm z (n:ℂ) 1,add_right_comm z (n:ℂ) (h:ℂ),add_re,natCast_re] at hu
    simp only [logProd,Finset.sum_range_succ,Nat.cast_succ,← add_assoc z.re,add_sub_cancel_right]
      at ih ⊢
    linarith only [hu,ih]

lemma gamma_seq_log (hz : 0 < z.re) {n : ℕ} (hn : 0 < n) :
    Real.log ‖GammaSeq z n‖ =
    z.re * Real.log n + Real.log (n.factorial : ℝ) - logProd z (n+1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have ht (j : ℕ) (_ : j ∈ Finset.range (n+1)) : ‖z+(j:ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (nz_re (by simp; linarith [Nat.cast_nonneg (α := ℝ) j]))
  rw [GammaSeq,norm_div,norm_mul,← ofReal_natCast n,norm_cpow_eq_rpow_re_of_pos hp,
    Complex.norm_natCast,norm_prod,Real.log_div (by positivity) (Finset.prod_ne_zero_iff.mpr ht),
    Real.log_mul (by positivity) hf.ne',Real.log_rpow hp,Real.log_prod ht,logProd]

lemma gamma_step (hz : 1 < z.re) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    2*(Real.log ‖Gamma (z+h)‖ - Real.log ‖Gamma z‖) ≤
      h*(2*Real.log ‖z‖ + 1/(z.re-1)) := by
  have ht (u : ℂ) (hu : 0 < u.re) :
      Tendsto (fun n => Real.log ‖GammaSeq u n‖) atTop (𝓝 (Real.log ‖Gamma u‖)) :=
    (GammaSeq_tendsto_Gamma u).norm.log (norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos hu))
  have hp : 0 < z.re := by linarith
  have ht1 := ht (z+1) (by simp; linarith)
  rw [Gamma_add_one _ (nz_re hp),norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (nz_re hp))
    (norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos hp))] at ht1
  have ht2 := ht (z+h) (by simp; linarith)
  have hu := ((ht2.sub (((ht z hp).const_mul (1-h)).add (ht1.const_mul h))).const_mul 2)
  have hl : 2*(Real.log ‖Gamma (z+h)‖ - ((1-h)*Real.log ‖Gamma z‖ +
      h*(Real.log ‖z‖ + Real.log ‖Gamma z‖))) ≤ h/(z.re-1) := by
    apply le_of_tendsto hu
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [gamma_seq_log (by simp; linarith : 0 < (z+(h:ℂ)).re) hn, gamma_seq_log hp hn,
      gamma_seq_log (by simp; linarith : 0 < (z+1).re) hn,add_re,ofReal_re,add_re,one_re]
    linarith only [log_prod_step hz hh hh' (n+1),
      div_nonneg hh (by linarith [Nat.cast_nonneg (α := ℝ) (n+1)] : 0 ≤ z.re+↑(n+1:ℕ)-1)]
  rw [div_eq_mul_one_div h] at hl
  linarith

lemma psi_upper (hz : 1 < z.re) :
    (digamma z).re ≤ Real.log ‖z‖ + 1/(2*(z.re-1)) := by
  have hp : 0 < z.re := by linarith
  have hn := Gamma_ne_zero_of_re_pos hp
  let g := fun v : ℂ => Gamma (z+v) / Gamma z
  have he : g (↑(0:ℝ)) = 1 := by simp [g,hn]
  have hg : HasDerivAt g (digamma z) (↑(0:ℝ)) := by
    rw [ofReal_zero]
    have hd := ((differentiableAt_Gamma (z+0) (gamma_p (by simpa))).hasDerivAt.comp
      (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add z)).div_const (Gamma z)
    simp only [add_zero,mul_one] at hd
    exact hd
  have hd := ((Complex.hasDerivAt_log (z := g (↑(0:ℝ))) (by rw [he]; simp)).comp _ hg)
  rw [he,inv_one,one_mul] at hd
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.real_of_complex).2
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with h hh hu
  change 0 < h at hh
  change h < 1 at hu
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,he,Complex.log_one,zero_re,
    sub_zero,sub_zero,div_le_iff₀ hh, Complex.log_re]
  have hn' := Gamma_ne_zero_of_re_pos (s := z+h) (by simp; linarith)
  rw [show g h = Gamma (z+h) / Gamma z from rfl, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hn') (norm_ne_zero_iff.mpr hn)]
  rw [show 1/(2*(z.re-1)) = (1/(z.re-1))/2 by field_simp [show z.re-1 ≠ 0 by linarith]]
  linarith [gamma_step hz hh.le hu.le]

end PrimeWindow.Zeta
end

end

/-! Combine the completed function estimate with the four-frequency
inequality. The two rectangles correspond to 37 ≤ p ≤ 43 and p ≥ 47. -/

section

open Complex Set Metric Filter Topology

noncomputable section
namespace PrimeWindow.Zeta

variable {s : ℂ}

lemma xi_log (hs : 1 < s.re) :
    logDeriv xi s = (s-1)⁻¹ + logDeriv riemannZeta s - Real.log Real.pi / (2:ℂ)
      + digamma (s/2+1) / 2 := by
  let u := fun v : ℂ => (Real.log Real.pi : ℂ)*(-v/2)
  let g := fun v : ℂ => v/2+1
  have he : xi =ᶠ[𝓝 s] fun v => (v-1) * riemannZeta v * exp (u v) * Gamma (g v) * 2 := by
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs)] with v hv
    change 1 < v.re at hv
    rw [xi_factor (by linarith) (by rintro rfl; simp at hv),
      cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero : (Real.pi:ℂ) ≠ 0),
      ← ofReal_log Real.pi_pos.le]
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  have h1 := sub_ne_zero.mpr hn
  have h2 := riemannZeta_ne_zero_of_one_le_re hs.le
  have h3 := exp_ne_zero (u s)
  have hp : 0 < (g s).re := by simp [g]; linarith
  have h4 := Gamma_ne_zero_of_re_pos hp
  have hd1 := (hasDerivAt_id' s).sub_const (1:ℂ)
  have hd2 := differentiableAt_riemannZeta hn
  have hd3 : HasDerivAt u ((Real.log Real.pi : ℂ)*(-1/2)) s :=
    (((hasDerivAt_id' s).neg.div_const 2).const_mul _)
  have hd4 : HasDerivAt g (1/2) s := ((hasDerivAt_id' s).div_const 2).add_const _
  have hg := differentiableAt_Gamma _ (gamma_p hp)
  have hex : logDeriv (fun v => exp (u v)) s = (Real.log Real.pi : ℂ)*(-1/2) := by
    rw [logDeriv_apply,hd3.cexp.deriv,mul_div_cancel_left₀ _ h3]
  have hga : logDeriv (fun v => Gamma (g v)) s = digamma (g s) * (1/2) := by
    change logDeriv (Gamma ∘ g) s = _
    rw [logDeriv_comp hg hd4.differentiableAt,hd4.deriv,digamma_def]
  rw [(logDeriv_congr_nhds he).eq_of_nhds,logDeriv_mul_const _ _ (by norm_num : (2:ℂ) ≠ 0),
    logDeriv_mul (f := fun v => (v-1)*riemannZeta v * exp (u v)) (g := fun v => Gamma (g v)) s (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
      ((hd1.differentiableAt.mul hd2).mul hd3.cexp.differentiableAt)
      (hg.comp _ hd4.differentiableAt),
    logDeriv_mul (f := fun v => (v-1)*riemannZeta v) (g := fun v => exp (u v)) s (mul_ne_zero h1 h2) h3
      (hd1.differentiableAt.mul hd2) hd3.cexp.differentiableAt,
    logDeriv_mul (f := fun v => v-1) (g := riemannZeta) s h1 h2 hd1.differentiableAt hd2,hex,hga,
    logDeriv_apply (fun v => v-1),hd1.deriv,one_div]
  unfold g
  ring

lemma d_identity {σ t : ℝ} (hs : 1 < σ) :
    D σ t + (logDeriv xi (point σ t)).re =
    (point σ t - 1)⁻¹.re + (digamma (point σ t / 2 + 1)).re / 2 -
      Real.log Real.pi / 2 := by
  have hu := xi_log (s := point σ t) (by simpa)
  rw [hu]
  change -(logDeriv riemannZeta (point σ t)).re + _ = _
  simp only [add_re,sub_re,div_ofNat_re,ofReal_re]
  ring

lemma log_pi_low : 1.09 ≤ Real.log Real.pi :=
  le_trans (by linarith [Real.log_three_gt_d9] : 1.09 ≤ Real.log 3)
    (Real.log_le_log (by norm_num) Real.pi_gt_three.le)

lemma d_at_zero {σ : ℝ} (hs : 1 < σ) (hu : σ ≤ 1.04) :
    D σ 0 ≤ 1/(σ-1) + 0.22 := by
  let z := point σ 0 / 2 + 1
  have hr : z.re = σ/2+1 := by simp [z]
  have hm : ‖z‖ ≤ 1.52 := by
    have h := norm_le_abs_re_add_abs_im z
    rw [hr,abs_of_pos (by linarith : 0 < σ/2+1),show z.im = 0 by simp [z],abs_zero] at h
    linarith
  have hb : 1/(2*(z.re-1)) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < ‖z‖ by linarith [re_le_norm z])
  have he : (point σ 0-1)⁻¹.re = 1/(σ-1) := by
    simp [point,← ofReal_one,← ofReal_sub,← ofReal_inv,one_div]
  have hd := d_identity hs (t := 0)
  rw [he] at hd
  have hg := psi_upper (show 1 < z.re by linarith)
  unfold z at hg hr hm hb hl
  linarith only [hg,hm,hb,hl,hd,log_pi_low,xi_pos (show 1 < (point σ 0).re by simpa)]

lemma psi_shift (hz : 0 < s.re) (n : ℕ) :
    (digamma s).re ≤ (digamma (s+n)).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (s+n).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ,← add_assoc,digamma_apply_add_one _ (gamma_p hp),add_re,inv_re]
    exact ih.trans (le_add_of_nonneg_right (div_nonneg hp.le (normSq_nonneg _)))

lemma d_at_height {σ t : ℝ} (hs : 1 < σ) (hu : σ ≤ 1.032)
    (ht : 0.9 ≤ |t|) :
    D σ t + (logDeriv xi (point σ t)).re ≤ Real.log (12+|t|/2)/2 - 0.47 := by
  let z := point σ t / 2 + 1
  let y := z + ↑(9:ℕ)
  have hr : z.re = σ/2+1 := by simp [z]
  have hy : y.re = σ/2+10 := by simp [y,hr]; ring
  have hi : y.im = t/2 := by simp [y,z]
  have hn : ‖y‖ ≤ 12+|t|/2 := by
    have hb := norm_le_abs_re_add_abs_im y
    rw [hi,hy,abs_of_pos (by linarith : 0 < σ/2+10),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
    linarith
  have hp : 0 < ‖y‖ := by linarith [re_le_norm y]
  have h1 : 1/(2*(y.re-1)) ≤ 0.056 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : (digamma z).re ≤ (digamma y).re := psi_shift (by linarith) 9
  have h3 := psi_upper (show 1 < y.re by linarith)
  have h4 := Real.log_le_log hp hn
  have h5 : (point σ t-1)⁻¹.re ≤ 0.04 := by
    have hn : 0.81 ≤ normSq (point σ t-1) := by
      simp only [normSq_apply,sub_re,sub_im,point_re,point_im,one_re,one_im]
      nlinarith [sq_abs t,sq_nonneg (σ-1)]
    rw [inv_re,div_le_iff₀ (by linarith),sub_re,point_re,one_re]
    linarith
  have hg : (digamma z).re ≤ Real.log (12+|t|/2) + 0.056 := by linarith
  unfold z at hg
  linarith only [d_identity hs (t := t),hg,h5,log_pi_low]

lemma d_multiple {σ t K : ℝ} (hs : 1 < σ) (hu : σ ≤ 1.032)
    (ht : 0.9 ≤ |t|) (hk : Real.log (12+|t|/2) ≤ K) (a : ℝ) (ha : 1 ≤ a) :
    D σ (a*t) ≤ (K+Real.log a)/2 - 0.47 := by
  have h0 : 0 < a := by linarith
  have h1 : 0.9 ≤ |a*t| := by rw [abs_mul,abs_of_pos h0]; nlinarith
  have h2 : 12+|a*t|/2 ≤ (12+|t|/2)*a := by rw [abs_mul,abs_of_pos h0];linarith
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) h0.ne'] at h3
  linarith only [d_at_height hs hu h1,xi_pos (s := point σ (a*t)) (by simpa),h3,hk]

def price (σ K : ℝ) :=
  14379 * (1/(σ-1)+0.22) + 24480 * (K/2-0.47) +
  14900*((K+0.694)/2-0.47) + 6000*((K+1.099)/2-0.47) + 1250*((K+1.388)/2-0.47)

lemma exclude {z : ℂ} {σ K β : ℝ} (hs : 1 < σ) (hu : σ ≤ 1.032)
    (hb : 0.99 ≤ β) (hr : β ≤ z.re)
    (hk : Real.log (12+|z.im|/2) ≤ K)
    (hcost : price σ K < 24480 * (1/(σ-β))) : F z ≠ 0 := by
  by_cases hx : 1 < z.re
  · exact F_ne hx
  have hp : 0 < z.re := by linarith
  by_cases ht : |z.im| < 0.9
  · have he := F_small hp
    have hh := norm_le_abs_re_add_abs_im (z-1)
    rw [sub_re,one_re,sub_im,one_im,sub_zero,abs_of_nonpos (by linarith : z.re-1 ≤ 0)] at hh
    intro h
    rw [h,zero_sub,norm_neg,norm_one,le_div_iff₀ hp] at he
    linarith
  intro h
  have hn : z ≠ 1 := by rintro rfl; simp [F] at h
  have hxi : xi z = 0 := by rw [xi_factor hp hn,F_eq hp hn,h]; ring
  let d := σ-z.re
  have hd : 0 < d := by unfold d;linarith
  have he : point σ z.im - d = z := by apply Complex.ext <;> simp [d]
  have h1 := xi_cost (s := point σ z.im) (by simpa) hd (by rw [he,hxi])
    (by rw [he];linarith)
  have h2 : 1/(σ-β) ≤ d⁻¹ := by rw [inv_eq_one_div];exact one_div_le_one_div_of_le hd (by unfold d;linarith)
  have h3 := d_at_height hs hu (le_of_not_gt ht)
  have hm := d_multiple hs hu (le_of_not_gt ht) hk
  have h4 := hm 4 (by norm_num)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h4
  norm_num at h4
  unfold price at hcost
  linarith only [hcost,h1,h2,h3,hk,h4,hm 2 (by norm_num),hm 3 (by norm_num),
    Real.log_two_lt_d9,Real.log_three_lt_d9,d_at_zero hs (by linarith),four_frequencies hs z.im]

theorem strip_low {z : ℂ} (hr : 0.9902 ≤ z.re) (ht : |z.im| ≤ 901) : F z ≠ 0 := by
  apply exclude (σ := 1.032) (K := 6.18) (by norm_num) le_rfl (by norm_num) hr
  · have h := Real.log_le_log (by positivity)
      (show 12+|z.im|/2 ≤ 2^5*(3*5) by linarith)
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]
  · norm_num [price]

theorem strip_high {z : ℂ} (hr : 0.9931 ≤ z.re) (ht : |z.im| ≤ 8601) : F z ≠ 0 := by
  apply exclude (σ := 1.023) (K := 8.44) (by norm_num) (by norm_num) (by norm_num) hr
  · have h := Real.log_le_log (by positivity)
      (show 12+|z.im|/2 ≤ 2^9*3^2 by linarith)
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  · norm_num [price]

end PrimeWindow.Zeta
end

open Complex Set Metric Filter Topology

noncomputable section
namespace PrimeWindow.Zeta

open scoped Interval

def Zone (a T : ℝ) : Prop :=
  ∀ z : ℂ, a - 0.0008 ≤ z.re → |z.im| ≤ T+1 → F z ≠ 0

variable {a T : ℝ}

def rightEdge : ℝ := 1 + 1/300000

theorem compact_bound (hc : Zone a T) (ha : 0.991 ≤ a) (ha' : a ≤ 0.994) (hu : T ≤ 8600) {z : ℂ}
    (hz : z ∈ Icc a rightEdge ×ℂ Icc (-T) T) :
    DifferentiableAt ℂ regularPart z ∧ ‖regularPart z‖ ≤ 8000000 := by
  obtain ⟨⟨hl,hr⟩,ht⟩ := mem_reProdIm.mp hz
  have ht' : |z.im| ≤ T := abs_le.mpr ht
  unfold rightEdge at hr
  have hz' := hc z (by linarith : a-0.0008 ≤ z.re) (by linarith)
  refine ⟨regularPart_diff (by linarith) hz', ?_⟩
  let s := point (1 + 1/1200) z.im
  have hs : Params s 30 := by
    refine ⟨by norm_num, by rw [show s.re = 1 + 1/1200 from point_re _ _]; norm_num, ?_⟩
    rw [show s.im = z.im from point_im _ _]
    have h := Real.log_le_log (by positivity) (by linarith : |z.im|+4 ≤ 2^14)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hw : ‖z-s‖ ≤ 1.00084-a := by
    have h := norm_le_abs_re_add_abs_im (z-s)
    simp only [sub_re,sub_im,s,point_re,point_im, sub_self,abs_zero,add_zero] at h
    exact h.trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hn (u : ℂ) (hu : u ∈ ball (0 : ℂ) (1.0016-a)) : F (s+u) ≠ 0 ∧ 0 < (s+u).re := by
    have hd := mem_ball_zero_iff.mp hu
    have hh : a-0.0008 ≤ (s+u).re := by
      rw [add_re,show s.re = 1+1/1200 from point_re _ _]
      linarith [neg_le_abs u.re,abs_re_le_norm u]
    refine ⟨hc _ hh ?_, by linarith⟩
    rw [add_im,show s.im = z.im from point_im _ _]
    linarith [abs_add_le z.im u.im,abs_im_le_norm u]
  have hi : ball (0 : ℂ) (1.0016-a) ⊆ closedBall 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hd := Disk.interior_bound (by linarith) (hs.disk.diff.mono hi)
    (fun u hu => (hn u hu).1) (fun u hu => hs.disk.bound u (hi hu)) (M := 53)
    (by linarith [hs.logs]) (by norm_num) (ρ := 0.00038) (by norm_num)
    (w := z-s) (by linarith)
  have hdiff := F_diff (hn (z-s) (mem_ball_zero_iff.mpr (by linarith))).2
  have he : logDeriv (localF s) (z-s) = logDeriv F z := by
    change logDeriv (F ∘ (fun u => s+u)) (z-s) = _
    rw [logDeriv_comp hdiff ((hasDerivAt_id' (z-s)).const_add s).differentiableAt,
      ((hasDerivAt_id' (z-s)).const_add s).deriv,mul_one,add_sub_cancel]
  rw [he] at hd
  have hi' : ‖z⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_eq_one_div,div_le_iff₀ (by linarith [re_le_norm z])]
    linarith [re_le_norm z]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  apply (add_le_add hd hi').trans
  apply le_trans (b := 2*53*(1.0016-0.991)/0.00038/0.00038+2)
  · gcongr
  · norm_num

lemma exp24 : Real.exp (-24) ≤ 1/25000000000 := by
  have h : (2.718:ℝ)^24 ≤ Real.exp 24 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [Real.exp_one_gt_d9] : 2.718 ≤ Real.exp 1) 24
    simpa only [Real.exp_one_pow,Nat.cast_ofNat] using hh
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma exp26 : Real.exp (-26) ≤ 1/190000000000 := by
  have h : (2.718:ℝ)^26 ≤ Real.exp 26 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [Real.exp_one_gt_d9] : 2.718 ≤ Real.exp 1) 26
    simpa only [Real.exp_one_pow,Nat.cast_ofNat] using hh
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem compact_error (hc : Zone a T) (ha : 0.991 ≤ a) (ha' : a ≤ 0.994)
    (hT : 0 ≤ T) (hu : T ≤ 8600) {L v E : ℝ}
    (hL : 2676 ≤ L) (hL' : L ≤ 300000) (hv : 1/1200000 ≤ v) (hv' : v ≤ 1)
    (hvt : 54.1 ≤ v*T^2) (he : Real.exp (L*(a-1)+0.001) ≤ E)
    (het : E*T ≤ 1/21000000) :
    ‖error L v rightEdge‖ ≤ 1 := by
  let b := rightEdge
  have hab : a ≤ b := by unfold b rightEdge; linarith
  have hb : 1 < b := by unfold b rightEdge; norm_num
  have hv0 : 0 < v := by linarith
  have hpoint (x t : ℝ) (hx : x ∈ Icc a b) (ht : |t| ≤ T) :
      ‖regularPart (point x t) * weight L v (point x t)‖ ≤
      8000000 * Real.exp (L*(x-1) + v*((x-1)^2-t^2)) := by
    have hz : point x t ∈ Icc a b ×ℂ Icc (-T) T := by
      rw [mem_reProdIm,point_re,point_im]
      exact ⟨hx,abs_le.mp ht⟩
    rw [norm_mul,weight_norm]
    exact mul_le_mul_of_nonneg_right (compact_bound hc ha ha' hu hz).2 (by positivity)
  have hrect : ‖integralError L v b T‖ ≤ 4/5 := by
    apply le_trans (rectangle (f := fun z => regularPart z * weight L v z) hab hT
      (V := 8000000*E) (H := 8000000*(1/190000000000)) ?_ ?_ ?_)
    · unfold b rightEdge
      linarith
    · intro z hz
      have hw : DifferentiableAt ℂ (weight L v) z := by unfold weight; fun_prop
      exact ((compact_bound hc ha ha' hu hz).1.mul hw).differentiableWithinAt
    · intro t ht
      apply (hpoint a t ⟨le_rfl,hab⟩ ht).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans _ he
      rw [Real.exp_le_exp]
      have hh : (a-1)^2 ≤ 0.001 := by nlinarith
      linarith [mul_nonneg hv0.le (sq_nonneg t),mul_le_mul_of_nonneg_left hh hv0.le]
    · intro x hx t ht
      apply (hpoint x t hx ht.le).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans _ exp26
      rw [Real.exp_le_exp,← sq_abs t,ht]
      have hx1 := hx.1
      have hx2 := hx.2
      unfold b rightEdge at hx2
      have hh : (x-1)^2 ≤ 1 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hh hv0.le,
        mul_le_mul_of_nonneg_left hx2 (by linarith : 0 ≤ L)]
  have hc' : D b 0 + 1/(b-1) ≤ 900000 := by
    have hh := D_real_bound (Y := Real.sqrt 300000) (by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num)
    rw [Real.sq_sqrt (by norm_num)] at hh
    unfold b rightEdge
    linarith
  have he : Real.exp (L*(b-1) + v*(b-1)^2 - v*T^2/2) ≤ 1/190000000000 := by
    apply le_trans _ exp26
    rw [Real.exp_le_exp]
    unfold b rightEdge
    linarith
  have hsq : Real.sqrt (Real.pi/(v/2)) ≤ 4000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    linarith [Real.pi_lt_four]
  have htail : ‖error L v b - integralError L v b T‖ ≤ 1/5 := by
    apply (right_tail hb hv0 hT L).trans
    exact (mul_le_mul (mul_le_mul hc' he (by positivity) (by norm_num))
      hsq (by positivity) (by norm_num)).trans (by norm_num)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add htail hrect).trans (by norm_num))

theorem low_error {L v : ℝ} (hl : 2676 ≤ L) (hu : L ≤ 300000)
    (hv : 1/14800 ≤ v) (hv' : v ≤ 1) : ‖error L v rightEdge‖ ≤ 1 := by
  have hc : Zone 0.991 900 := fun _ hr ht => strip_low (by linarith) (by linarith)
  refine compact_error hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl hu (by linarith) hv' (by linarith) (E := 1/25000000000) ?_ (by norm_num)
  exact (Real.exp_le_exp.mpr (by linarith)).trans exp24

theorem high_error {L v : ℝ} (hl : 4318 ≤ L) (hu : L ≤ 300000)
    (hv : 1/1200000 ≤ v) (hv' : v ≤ 1) : ‖error L v rightEdge‖ ≤ 1 := by
  have hc : Zone 0.9939 8600 := fun _ hr ht => strip_high (by linarith) (by linarith)
  refine compact_error hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hu hv hv' (by linarith) (E := 1/190000000000) ?_ (by norm_num)
  exact (Real.exp_le_exp.mpr (by linarith)).trans exp26

theorem all_windows : OMA.R_oeis_a182750_R2.H2 := by
  apply middle_iff.mpr
  intro p r hpr h37 h383 hr hs hl hu
  have hp : (37 : ℝ) ≤ p := by exact_mod_cast h37
  have hp' : (p : ℝ) ≤ 383 := by exact_mod_cast h383
  have hp0 : 0 < (p : ℝ) := by linarith
  have hL : 2676 ≤ center p r := by
    unfold center
    nlinarith [show 0 < 1/(p : ℝ) by positivity]
  have hu' : center p r ≤ 300000 := by
    have he : 1/(p : ℝ) ≤ 1 := by rw [div_le_iff₀ hp0]; linarith
    unfold center
    linarith
  have h1 : 1/1200000 ≤ variance p := by
    unfold variance
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h2 : 4*variance p ≤ 1 := by
    unfold variance
    field_simp
    nlinarith
  have hb : 1 < rightEdge := by unfold rightEdge; norm_num
  apply of_errors h37 hr hs hb
  by_cases h : p ≤ 43
  · have hp43 : (p:ℝ) ≤ 43 := by exact_mod_cast h
    have h3 : 1/14800 ≤ variance p := by
      unfold variance
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h4 := low_error hL hu' h3 (by linarith)
    have h5 := low_error hL hu' (by linarith) h2
    linarith
  have h47 : 47 ≤ p := by
    by_contra! hp'
    interval_cases p <;> exact absurd hpr (by decide +kernel)
  have hp47 : (47:ℝ) ≤ p := by exact_mod_cast h47
  have h3 : 4318 ≤ center p r := by
    unfold center
    nlinarith [show 0 < 1/(p : ℝ) by positivity]
  have h4 := high_error h3 hu' h1 (by linarith)
  have h5 := high_error h3 hu' (by linarith) h2
  linarith

end PrimeWindow.Zeta
end

theorem OMA.solution : OMA.R_oeis_a182750_R2.H2 := PrimeWindow.Zeta.all_windows

end
