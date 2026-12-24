import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1
import Mathlib
-- Problem: Robin's criterion for the Riemann hypothesis, step R1.H2.R1.H2.R1.H4
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b215cf4eaf8776a79fc1a62eb0fcb7d18780a3e/proofs/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b215cf4eaf8776a79fc1a62eb0fcb7d18780a3e/reductions/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.lean (via LTS Wiki)
-- The lemmas up to `loss` are copied from these files (`height` from the second). New here: the lemma `contradiction` and the final theorem.

/-!
# Negative excursions of Nicolas's logarithm contradict Robin's inequality

For the lcm of the integers up to N, the exponent of p is the integer logarithm of N to base p. The Euler factors are
exact, primes up to √N contribute O(√N/N) to the tail and larger primes contribute O(∑ k⁻²) over k > √N. Together with
the change of height from theta to psi this gives `loss`: up to ε x^(-b), minus the logarithm of Nicolas's function at x
is at most log (σ(n)/n) - γ - log log log n for n = lcm(1, …, ⌊x⌋).

If minus that logarithm is at least c x^(-b) for arbitrarily large x, take ε = c/2. Then log (σ(n)/n) exceeds
γ + log log log n for some n > 5040, while Robin's inequality at n says the opposite.
-/
namespace RobinTransfer
open Real Filter Finset
open scoped ArithmeticFunction.sigma

lemma height {P : ℕ} (hP : 40≤P) : (P:ℝ)/8 ≤ log (Nat.lcmUpto P) := by
  have P40 : (40:ℝ)≤P := by exact_mod_cast hP
  have Ppos : (0:ℝ)<P+1 := by positivity
  have hlog := log_le_sub_one_of_pos (show 0<((P:ℝ)+1)/4 by positivity)
  rw [log_div (by positivity) (by norm_num)] at hlog
  have hfour : log 4 < 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_lt_d9]
  have hhalf : (1:ℝ)/2 < log 2 := by linarith only [log_two_gt_d9]
  have h := Chebyshev.psi_ge P
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  nlinarith [mul_le_mul_of_nonneg_left hhalf.le (show (0:ℝ)≤P by positivity)]

lemma logs {u v : ℝ} (hu : exp 1 ≤ u) (hv : u ≤ v) :
    log (log v) - log (log u) ≤ (v-u)/u := by
  have up : 0 < u := (exp_pos _).trans_le hu
  have vp := up.trans_le hv
  have lu : 1 ≤ log u := (le_log_iff_exp_le up).mpr hu
  have lvp : 0 < log v := by linarith [log_le_log up hv]
  have lup : 0 < log u := by linarith
  have a := log_le_sub_one_of_pos (div_pos vp up)
  rw [log_div vp.ne' up.ne'] at a
  have b := log_le_sub_one_of_pos (div_pos lvp lup)
  rw [log_div lvp.ne' lup.ne'] at b
  have s : log v / log u - 1 = (log v-log u)/log u := by field_simp
  rw [s] at b
  have h := div_le_self (sub_nonneg.mpr (log_le_log up hv)) lu
  have e : v/u-1=(v-u)/u := by field_simp
  linarith

private lemma localFactor (p : ℝ) (hp : 1<p) (k : ℕ) :
    (∑ i ∈ range (k+1), p^i) / p^k * (1-1/p) = 1-1/p^(k+1) := by
  have h := geom_sum_mul p (k+1)
  have pn : p ≠ 0 := by linarith
  rw [pow_succ] at h ⊢
  field_simp
  nlinarith

private theorem exactFactors (N : ℕ) :
    log ((σ 1 (Nat.lcmUpto N) : ℝ) / Nat.lcmUpto N) +
      log (∏ p ∈ Nat.primesLE N, (1-1/(p:ℝ))) =
      ∑ p ∈ Nat.primesLE N, log (1-1/(p:ℝ)^(p.log N + 1)) := by
  let S := Nat.primesLE N
  have prime (p : ℕ) (h : p ∈ S) : (1:ℝ)<p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
  have pos₁ (p : ℕ) (h : p ∈ S) : 0 < (1-1/(p:ℝ)) := by
    have hp := prime p h
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)
  have pos₂ (p : ℕ) (h : p ∈ S) : 0 < 1-1/(p:ℝ)^(p.log N+1) := by
    have hp := prime p h
    have a := one_lt_pow₀ hp (Nat.succ_ne_zero (p.log N))
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans a)).mpr a)
  have sigma : (σ 1 (Nat.lcmUpto N) : ℝ) = ∏ p ∈ S, ∑ i ∈ range (p.log N+1), (p:ℝ)^i := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (Nat.lcmUpto_ne_zero N), Nat.primeFactors_lcmUpto]
    push_cast
    apply prod_congr rfl
    intro p hp
    simp [Nat.factorization_lcmUpto N (Nat.prime_of_mem_primesLE hp)]
  have lcm : (Nat.lcmUpto N : ℝ) = ∏ p ∈ S, (p:ℝ)^(p.log N) := by
    exact_mod_cast Nat.lcmUpto_eq_prod_pow_log N
  have ratio : 0 < (σ 1 (Nat.lcmUpto N) : ℝ) / Nat.lcmUpto N := by
    apply div_pos
    · exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (Nat.lcmUpto_ne_zero N)
    · exact_mod_cast Nat.lcmUpto_pos N
  rw [← log_mul ratio.ne' (prod_pos pos₁).ne', ← log_prod (fun p h => (pos₂ p h).ne')]
  apply congrArg log
  rw [sigma,lcm,← prod_div_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun p h => localFactor _ (prime _ h) _

private lemma logLoss {A : ℝ} (hA : 2 ≤ A) : -log (1-1/A) ≤ 2/A := by
  have pos : 0 < 1-1/A := by
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have h := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at h
  apply h.trans
  have e : (1-1/A)⁻¹ - 1 = 1/(A-1) := by
    have h₁ : A ≠ 0 := by linarith
    have h₂ : A-1 ≠ 0 := by linarith
    rw [show 1-1/A = (A-1)/A by field_simp, inv_div]
    field_simp
    <;> ring
  rw [e,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma telescope (m : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (1/(m+i)-1/(m+i+1)) = 1/m-1/(m+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring_nf

private theorem tailEstimate : ∃ K : ℝ, ∀ᶠ x : ℝ in atTop,
    -(∑ p ∈ Nat.primesLE ⌊x⌋₊, log (1-1/(p:ℝ)^(p.log ⌊x⌋₊ + 1))) ≤ K/sqrt x := by
  refine ⟨24,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
  let m : ℝ := ⌊sqrt x⌋₊
  let N := ⌊x⌋₊
  have sq := sq_sqrt (by linarith : 0≤x)
  have sm := sqrt_nonneg x
  have ml : m ≤ sqrt x := Nat.floor_le sm
  have mu : sqrt x < m+1 := Nat.lt_floor_add_one _
  have mp : 0 < m := by nlinarith
  have nonneg (i : ℕ) : 0 ≤ 1/(m+i)-1/(m+i+1) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  rw [← sum_neg_distrib]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N, 12 * (1/(m+p)-1/(m+p+1)) := by
      apply sum_le_sum
      intro p h
      have ph := Nat.prime_of_mem_primesLE h
      have p2 : (2:ℝ)≤p := by exact_mod_cast ph.two_le
      let A := (p:ℝ)^(p.log N+1)
      have nx := Nat.lt_pow_succ_log_self ph.one_lt N
      have nA : (N:ℝ)+1 ≤ A := by
        dsimp [A]
        exact_mod_cast (Nat.succ_le_of_lt nx)
      have xx : x < (N:ℝ)+1 := Nat.lt_floor_add_one _
      have kp : 0 < p.log N := Nat.log_pos_iff.mpr ⟨Nat.le_of_mem_primesLE h,ph.one_lt⟩
      have pA : (p:ℝ)^2 ≤ A := by
        dsimp only [A]
        exact pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ kp)
      have den : (m+p)*(m+p+1) ≤ 6*A := by
        by_cases small : (p:ℝ) ≤ sqrt x
        · have a : m+p ≤ 2*sqrt x := by linarith
          have b : m+p+1 ≤ 3*sqrt x := by nlinarith
          nlinarith [mul_le_mul a b (by positivity) (by positivity)]
        · have a : m+p ≤ 2*p := by linarith
          have b : m+p+1 ≤ 3*p := by linarith
          nlinarith [mul_le_mul a b (by positivity) (by positivity)]
      apply (logLoss (A:=A) (by linarith)).trans
      have pos : 0 < m+(p:ℝ) := by positivity
      have pos' : 0 < m+(p:ℝ)+1 := by positivity
      have e : 12 * (1/(m+p)-1/(m+p+1)) = 12 / ((m+p)*(m+p+1)) := by field_simp;ring
      rw [e, div_le_div_iff₀ (by linarith) (mul_pos pos pos')]
      linarith
    _ ≤ ∑ p ∈ range (N+1), 12 * (1/(m+p)-1/(m+p+1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun p h => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE h))
      · exact fun p _ _ => mul_nonneg (by norm_num) (nonneg p)
    _ ≤ 24 / sqrt x := by
      rw [← mul_sum,telescope]
      have h : 0 ≤ 1/(m+((N+1:ℕ):ℝ)) := by positivity
      have r : 12/m ≤ 24/sqrt x := by
        rw [div_le_div_iff₀ mp (sqrt_pos.2 (by linarith))]
        nlinarith
      apply le_trans _ r
      calc _ ≤ 12*(1/m) := mul_le_mul_of_nonneg_left (sub_le_self _ h) (by norm_num)
           _ = _ := by ring

theorem loss (b : ℝ) (bh : b < 1/2) (ε : ℝ) (he : 0 < ε) : ∀ᶠ x : ℝ in atTop,
    -(log (exp eulerMascheroniConstant * log (Chebyshev.theta x) *
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1-1/(p:ℝ)))) - ε*x^(-b) ≤
      log ((σ 1 (Nat.lcmUpto ⌊x⌋₊) : ℝ)/Nat.lcmUpto ⌊x⌋₊) - eulerMascheroniConstant -
        log (log (log (Nat.lcmUpto ⌊x⌋₊))) := by
  obtain ⟨K,tail⟩ := tailEstimate
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := 32*|C|+|K|+1
  have decay := (tendsto_rpow_atTop (show 0<(1/2:ℝ)-b by linarith)).eventually_ge_atTop (D/ε)
  have large := tendsto_sqrt_atTop.eventually_ge_atTop (32*|C|)
  filter_upwards [tail,decay,large,eventually_ge_atTop (128:ℝ)] with x ht hd hl hx
  let N := ⌊x⌋₊
  have xp : 0<x := by linarith
  have hp : 0<sqrt x := sqrt_pos.2 xp
  have sq := sq_sqrt xp.le
  have n40 : 40 ≤ N := Nat.le_floor (by push_cast; linarith)
  have psi : Chebyshev.psi x = log (Nat.lcmUpto N) := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have height := height n40
  have xf := Nat.lt_floor_add_one x
  change x < (N:ℝ)+1 at xf
  have loss := hC x
  have small := mul_le_mul_of_nonneg_right hl hp.le
  have theta : x/32 ≤ Chebyshev.theta x := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hp.le]
  have tp : 0 < Chebyshev.theta x := by linarith
  have te : exp 1 ≤ Chebyshev.theta x := by linarith [exp_one_lt_three]
  have cmp := logs te (Chebyshev.theta_le_psi x)
  have ratio : (Chebyshev.psi x-Chebyshev.theta x)/Chebyshev.theta x ≤ 32*|C|/sqrt x := by
    rw [div_le_div_iff₀ tp hp]
    calc _ ≤ C*sqrt x*sqrt x := mul_le_mul_of_nonneg_right loss hp.le
         _ ≤ |C| * x := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) xp.le, congrArg (C*·) sq]
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left theta (abs_nonneg C)]
  have poweq : x^(1/2-b:ℝ)=sqrt x*x^(-b) := by rw [sqrt_eq_rpow,←rpow_add xp] <;> ring_nf
  change D/ε ≤ x^(1/2-b:ℝ) at hd
  rw [poweq,div_le_iff₀ he] at hd
  have allowed : (32*|C|+K)/sqrt x ≤ ε*x^(-b) := by
    rw [div_le_iff₀ hp]
    dsimp [D] at hd
    linarith [le_abs_self K]
  have Ppos : 0 < ∏ p ∈ Nat.primesLE N, (1-1/(p:ℝ)) := by
    apply prod_pos
    intro p h
    have p1 : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr p1)
  have F := exactFactors N
  change -log (exp eulerMascheroniConstant * log (Chebyshev.theta x) * _) - _ ≤ _
  rw [log_mul (mul_pos (exp_pos _) (log_pos (by linarith))).ne' Ppos.ne',
    log_mul (exp_pos _).ne' (log_pos (by linarith : 1 < Chebyshev.theta x)).ne',log_exp]
  have combined := cmp.trans ratio
  rw [psi] at combined
  rw [add_div] at allowed
  linarith

/-- Robin's inequality fails at an lcm once Nicolas's logarithm is as negative as the loss allows. -/
theorem contradiction {b : ℝ} (bh : b < 1/2)
    (exc : ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      c * x ^ (-b) ≤ -(log (exp eulerMascheroniConstant * log (Chebyshev.theta x) *
        ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))))) :
    ¬ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n) := by
  intro robin
  obtain ⟨c, hc, exc⟩ := exc
  obtain ⟨X, hX⟩ := eventually_atTop.mp (loss b bh (c/2) (half_pos hc))
  obtain ⟨x, hx, hex⟩ := exc (max X 5041)
  have h := hX x ((le_max_left _ _).trans hx)
  have hx1 : (5041 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have gap : 0 < c/2 * x^(-b) := mul_pos (half_pos hc) (rpow_pos_of_pos (by linarith) _)
  have hP : 5041 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  generalize ⌊x⌋₊ = P at h hex hP
  have dvd : P ∣ Nat.lcmUpto P :=
    Finset.dvd_lcm (s := Finset.Icc 1 P) (f := id) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hn : 5040 < Nat.lcmUpto P := lt_of_lt_of_le hP (Nat.le_of_dvd (Nat.lcmUpto_pos _) dvd)
  have up := robin _ hn
  have n5040 : (5040 : ℝ) < Nat.lcmUpto P := by exact_mod_cast hn
  have np : (0 : ℝ) < Nat.lcmUpto P := by linarith
  have sp : 0 < (σ 1 (Nat.lcmUpto P) : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (Nat.lcmUpto_ne_zero P)
  have ln : 1 < log (Nat.lcmUpto P) :=
    (lt_log_iff_exp_lt np).mpr (by linarith [exp_one_lt_three])
  have up' : (σ 1 (Nat.lcmUpto P) : ℝ) / Nat.lcmUpto P <
      exp eulerMascheroniConstant * log (log (Nat.lcmUpto P)) := by
    rw [div_lt_iff₀ np]
    exact up.trans_eq (by ring)
  have lt := log_lt_log (div_pos sp np) up'
  rw [log_mul (exp_pos _).ne' (log_pos ln).ne', log_exp] at lt
  linarith

end RobinTransfer

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1.H4 :=
  fun _ _ bh exc => RobinTransfer.contradiction bh exc
