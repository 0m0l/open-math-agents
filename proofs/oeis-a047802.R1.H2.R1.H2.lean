import OMAReductions.R_oeis_a047802_R1_H2_R1
import Mathlib

/-!
# An elementary bound for two short Euler products

Credit: @lastguru-net.

The requested inequalities can also be deduced from Dusart's explicit Mertens
estimates. Here the starting point is the elementary bound ψ(t) ≤ 1.42 t.
A single signed combination of harmonic sums approximates the constant
function. Insert this combination into the von Mangoldt divisor identity for
the sums of log n / n. This gives bounds of opposite signs on M(x) − log x,
where M sums Λ(n)/n. The two errors are deliberately unequal.

The finite coefficients and two majorants were found by linear programming.
Integer calculations below verify the majorants on the whole finite range.
For larger arguments an analytic harmonic sum estimate suffices. Explicit
bounds on the higher prime powers then transfer the estimate to the sum
of log p / p. A finite prime sieve covers the initial segment. Finally,
discrete summation by parts gives both products with the required cutoffs.
The computation uses only the Lean kernel.
-/

/-! ## Basic sums -/

namespace Mert
open Finset Real

noncomputable def M (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (n:ℝ)
noncomputable def P (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, log (p:ℝ) / (p:ℝ)
noncomputable def H (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, 1 / (n:ℝ)
noncomputable def S (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, log (n:ℝ) / (n:ℝ)
end Mert

/-! ## Harmonic and logarithmic estimates -/

namespace Mert
open Finset Real

/-- Two nested sequences of bounds have a common separating constant. -/
lemma sum_bracket (a b : ℕ → ℝ) (N : ℕ)
    (h : ∀ n ≥ N, a n ≤ b n)
    (ha : ∀ n ≥ N, a n ≤ a (n+1)) (hb : ∀ n ≥ N, b (n+1) ≤ b n) :
    ∃ c : ℝ, ∀ n ≥ N, a n ≤ c ∧ c ≤ b n := by
  have nest (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) :
      a i ≤ a j ∧ b j ≤ b i := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ j hj ih =>
      exact ⟨ih.1.trans (ha j (hi.trans hj)), (hb j (hi.trans hj)).trans ih.2⟩
  have hcross (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) : a i ≤ b j := by
    rcases le_total i j with hij | hji
    · exact (nest i j hi hij).1.trans (h j hj)
    · exact (h i hi).trans (nest j i hj hji).2
  refine ⟨sSup (a '' Set.Ici N), ?_⟩
  intro n hn
  have up : ∀ x ∈ a '' Set.Ici N, x ≤ b n := by
    rintro _ ⟨i, hi, rfl⟩
    exact hcross i n hi hn
  have mem : a n ∈ a '' Set.Ici N := ⟨n, hn, rfl⟩
  exact ⟨le_csSup ⟨b n, up⟩ mem, csSup_le ⟨a n, mem⟩ up⟩

/-- The arithmetic and harmonic means of the reciprocal endpoints bound
the logarithmic increment from above and below respectively. -/
lemma log_step_bracket {x : ℝ} (hx : 0 < x) :
    2 / (2*x+1) ≤ log (x+1) - log x ∧
    log (x+1) - log x ≤ 1 / (2*x) + 1 / (2*(x+1)) := by
  have hp : 0 < x+1 := by positivity
  rw [← log_div hp.ne' hx.ne']
  constructor
  · have hh := Real.hasSum_log_one_add_inv hx
    have hh' := hh.summable.sum_le_tsum ({0} : Finset ℕ) (fun _ _ => by positivity)
    rw [hh.tsum_eq] at hh'
    rw [show (x+1)/x = 1 + x⁻¹ by field_simp]
    simpa [div_eq_mul_inv] using hh'
  · have hone : 1 ≤ (x+1)/x := (le_div_iff₀ hx).mpr (by linarith)
    have hh := Real.self_le_sinh_iff.mpr (Real.log_nonneg hone)
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith)] at hh
    apply hh.trans
    rw [inv_div]
    field_simp
    linarith

lemma H_succ (n : ℕ) : H (n+1) = H n + 1 / ((n:ℝ)+1) := by
  unfold H
  rw [← Nat.cast_succ, Nat.floor_natCast, Nat.floor_natCast, sum_Icc_succ_top (by omega)]

lemma H_integer_error : ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n →
    1 / (2*(n:ℝ)+1) ≤ H n - log n - c ∧ H n - log n - c ≤ 1 / (2*(n:ℝ)) := by
  let a (n : ℕ) := H n - log n - 1 / (2*(n:ℝ))
  let b (n : ℕ) := H n - log n - 1 / (2*(n:ℝ)+1)
  have interval (n : ℕ) (hn : 1 ≤ n) : a n ≤ b n := by
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _
  have low (n : ℕ) (hn : 1 ≤ n) : a n ≤ a (n+1) := by
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [a]
    rw [Nat.cast_succ, H_succ]
    have eq : 1 / (2*((n:ℝ)+1)) = 1 / ((n:ℝ)+1) / 2 := by field_simp
    linarith only [(log_step_bracket hp).2, eq]
  have high (n : ℕ) (hn : 1 ≤ n) : b (n+1) ≤ b n := by
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [b]
    rw [Nat.cast_succ, H_succ]
    have hq : 1 / ((n:ℝ)+1) ≤ 1 / (2*(n:ℝ)+1) + 1 / (2*((n:ℝ)+1)+1) := by
      field_simp
      linarith
    have eq : 2 / (2*(n:ℝ)+1) = 2 * (1 / (2*(n:ℝ)+1)) := by ring
    linarith only [(log_step_bracket hp).1, hq, eq]
  obtain ⟨c, hc⟩ := sum_bracket a b 1 interval low high
  refine ⟨c, ?_⟩
  intro n hn
  obtain ⟨hl, hu⟩ := hc n hn
  dsimp [a, b] at hl hu
  constructor <;> linarith

theorem Hest : ∃ c : ℝ, ∀ t : ℝ, 83 ≤ t → |H t - Real.log t - c| ≤ 0.51 / t := by
  obtain ⟨c, hc⟩ := H_integer_error
  refine ⟨c, ?_⟩
  intro t ht
  let n := ⌊t⌋₊
  have hn : 83 ≤ n := Nat.le_floor (by norm_num; exact ht)
  have hn' : (83 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have tp : 0 < t := by linarith
  have hl : (n : ℝ) ≤ t := Nat.floor_le tp.le
  have hu : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have heq : H t = H n := by unfold H; rw [Nat.floor_natCast]
  rw [heq, abs_le]
  constructor
  · have hm := (hc (n+1) (by omega)).1
    rw [Nat.cast_succ, H_succ] at hm
    have hr : 1 / ((n:ℝ)+1) - 1 / (2*((n:ℝ)+1)+1) ≤ 0.51 / ((n:ℝ)+1) := by
      field_simp
      linarith
    have hr' := hr.trans (div_le_div_of_nonneg_left (by norm_num) tp hu)
    linarith only [hm, hr', Real.log_le_log tp hu]
  · have hm := (hc n (by omega)).2
    have hr : 1 / (2*(n:ℝ)) ≤ 0.51 / t := by
      rw [div_le_div_iff₀ (by positivity) tp]
      linarith
    linarith only [hm, hr, Real.log_le_log hp hl]

lemma S_succ (n : ℕ) : S (n+1) = S n + log ((n:ℝ)+1) / ((n:ℝ)+1) := by
  unfold S
  rw [← Nat.cast_succ, Nat.floor_natCast, Nat.floor_natCast, sum_Icc_succ_top (by omega)]

lemma log_square_step {x : ℝ} (hx : 3 ≤ x) :
    log (x+1) / (x+1) ≤ (log (x+1))^2 / 2 - (log x)^2 / 2 ∧
    (log (x+1))^2 / 2 - (log x)^2 / 2 ≤ log x / x := by
  have hlt : x < x+1 := by linarith
  have hp : 0 < x := by linarith
  have he : exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have deriv (u : ℝ) (hu : x ≤ u) :
      HasDerivAt (fun t => (log t)^2 / 2) (log u / u) u := by
    have h := ((Real.hasDerivAt_log (hp.trans_le hu).ne').pow 2).div_const 2
    convert h using 1
    all_goals first | rfl | (norm_num; rw [div_eq_mul_inv]; ring)
  obtain ⟨v, hv, h⟩ := exists_hasDerivAt_eq_slope (fun t => (log t)^2 / 2)
    (fun t => log t / t) hlt (fun u hu => (deriv u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => deriv u hu.1.le)
  rw [show x+1-x=1 by ring, div_one] at h
  rw [← h]
  have hev := he.trans hv.1.le
  exact ⟨Real.log_div_self_antitoneOn hev (hev.trans hv.2.le) hv.2.le,
    Real.log_div_self_antitoneOn he hev hv.1.le⟩

lemma S_integer_error : ∃ c : ℝ, ∀ n : ℕ, 3 ≤ n →
    0 ≤ S n - (log n)^2 / 2 - c ∧ S n - (log n)^2 / 2 - c ≤ log n / n := by
  let a (n : ℕ) := S n - (log n)^2 / 2 - log n / n
  let b (n : ℕ) := S n - (log n)^2 / 2
  have interval (n : ℕ) (hn : 3 ≤ n) : a n ≤ b n := by
    have hp : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact sub_le_self _ (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
  have low (n : ℕ) (hn : 3 ≤ n) : a n ≤ a (n+1) := by
    have hp : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [a]
    rw [Nat.cast_succ, S_succ]
    linarith only [(log_square_step hp).2]
  have high (n : ℕ) (hn : 3 ≤ n) : b (n+1) ≤ b n := by
    have hp : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [b]
    rw [Nat.cast_succ, S_succ]
    linarith only [(log_square_step hp).1]
  obtain ⟨c, hc⟩ := sum_bracket a b 3 interval low high
  refine ⟨c, ?_⟩
  intro n hn
  obtain ⟨hl, hu⟩ := hc n hn
  dsimp [a, b] at hl hu
  constructor <;> linarith

theorem Sest : ∃ c : ℝ, ∀ t : ℝ, 500 ≤ t →
    |S t - (Real.log t)^2 / 2 - c| ≤ 1.002 * Real.log t / t := by
  obtain ⟨c, hc⟩ := S_integer_error
  refine ⟨c, ?_⟩
  intro t ht
  let n := ⌊t⌋₊
  have hn : 500 ≤ n := Nat.le_floor (by norm_num; exact ht)
  have hn' : (500 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have tp : 0 < t := by linarith
  have hl : (n : ℝ) ≤ t := Nat.floor_le tp.le
  have hu : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have heq : S t = S n := by unfold S; rw [Nat.floor_natCast]
  have hnlog : 0 ≤ log n := Real.log_nonneg (by linarith)
  have htlog : 0 ≤ log t := Real.log_nonneg (by linarith)
  have hlo := Real.log_le_log hp hl
  have hhi := Real.log_le_log tp hu
  have tail : log n / n ≤ 1.002 * log t / t := by
    rw [div_le_div_iff₀ hp tp]
    calc
      _ ≤ log t * t := mul_le_mul_of_nonneg_right hlo tp.le
      _ ≤ log t * (1.002 * n) := mul_le_mul_of_nonneg_left (by linarith) htlog
      _ = _ := by ring
  rw [heq, abs_le]
  constructor
  · have hm := (hc (n+1) (by omega)).1
    rw [Nat.cast_succ, S_succ] at hm
    have step := log_square_step (show (3:ℝ) ≤ n by linarith)
    have hsq := pow_le_pow_left₀ htlog hhi 2
    linarith only [hm, step.1, step.2, hsq, tail]
  · have hm := (hc n (by omega)).2
    have hsq := pow_le_pow_left₀ hnlog hlo 2
    linarith only [hm, hsq, tail]

end Mert

namespace Mert
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)

/-- Count the terms of a finite divisor sum by fixing the first factor. -/
lemma von_weight (f : ℕ → ℝ) (n N : ℕ) (h : n ≤ N) :
    (∑ i ∈ Icc 1 n, log (i:ℝ) * f i) =
      ∑ m ∈ Icc 1 N, vonMangoldt m * ∑ k ∈ Icc 1 (n/m), f (m*k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (n+1).divisors = (Icc 1 N).filter (· ∣ n+1) := by
      ext m
      rw [mem_filter, mem_Icc]
      constructor
      · intro hm
        have hmd := Nat.dvd_of_mem_divisors hm
        exact ⟨⟨Nat.pos_of_mem_divisors hm, (Nat.le_of_dvd (Nat.succ_pos n) hmd).trans h⟩, hmd⟩
      · exact fun hm => Nat.mem_divisors.mpr ⟨hm.2, Nat.succ_ne_zero n⟩
    rw [sum_Icc_succ_top (Nat.succ_pos _), ih (Nat.le_of_succ_le h),
      ← vonMangoldt_sum, hd, sum_mul, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m ∣ n+1
    · have hmul := Nat.mul_div_cancel' hm
      rw [Nat.succ_div_of_dvd hm] at hmul
      rw [if_pos hm, Nat.succ_div_of_dvd hm, sum_Icc_succ_top (Nat.succ_pos _), hmul, mul_add]
    · rw [if_neg hm, add_zero, Nat.succ_div_of_not_dvd hm]

theorem dirichlet (x : ℝ) :
    S x = ∑ m ∈ Icc 1 ⌊x⌋₊, (vonMangoldt m / (m:ℝ)) * H (x/m) := by
  have h := von_weight (fun k => 1 / (k:ℝ)) ⌊x⌋₊ ⌊x⌋₊ le_rfl
  unfold S H
  simp only [mul_one_div] at h
  rw [h]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.floor_div_natCast, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma von_factorial (n N : ℕ) (hn : n ≤ N) :
    log (Nat.factorial n) = ∑ m ∈ Icc 1 N, vonMangoldt m * ((n / m : ℕ) : ℝ) := by
  have h := von_weight (fun _ => 1) n N hn
  simp only [mul_one, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  rw [← h]
  clear h hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _), Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'), ih, add_comm]

lemma psi_indicator {n N : ℕ} (h : n ≤ N) :
    Chebyshev.psi n = ∑ m ∈ Icc 1 N, if m ≤ n then vonMangoldt m else 0 := by
  rw [Chebyshev.psi, Nat.floor_natCast, ← sum_filter]
  congr 1
  ext i
  simp only [mem_Ioc, mem_filter, mem_Icc]
  omega

lemma psi_choose {n h : ℕ} (hh : h ≤ n-h) :
    Chebyshev.psi n - Chebyshev.psi (↑(n-h : ℕ)) ≤ log (n.choose h) := by
  have ha : h ≤ n := by omega
  have hc : log (n.choose h) = log (Nat.factorial n) -
      log (Nat.factorial h) - log (Nat.factorial (n-h)) := by
    have hu : (0 : ℝ) < n.choose h := by exact_mod_cast Nat.choose_pos ha
    have hv : (0 : ℝ) < Nat.factorial h := by exact_mod_cast Nat.factorial_pos h
    have hw : (0 : ℝ) < Nat.factorial (n-h) := by exact_mod_cast Nat.factorial_pos _
    have eq := congrArg (fun i : ℕ => log i) (Nat.choose_mul_factorial_mul_factorial ha)
    rw [Nat.cast_mul, Nat.cast_mul, log_mul (mul_pos hu hv).ne' hw.ne',
      log_mul hu.ne' hv.ne'] at eq
    linarith
  rw [hc, von_factorial n n le_rfl, von_factorial h n ha, von_factorial (n-h) n (by omega),
    psi_indicator (le_refl n), psi_indicator (Nat.sub_le n h), ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm0, hmn⟩ := mem_Icc.mp hm
  rw [if_pos hmn]
  have hmpos : 0 ≤ vonMangoldt m := vonMangoldt_nonneg
  by_cases hm' : m ≤ n-h
  · have hdiv : ((h/m:ℕ):ℝ) + (( (n-h)/m:ℕ):ℝ) ≤ ((n/m:ℕ):ℝ) := by
      exact_mod_cast (show h/m + (n-h)/m ≤ n/m from
        Nat.div_add_div_le_add_div.trans_eq (by rw [Nat.add_sub_of_le ha]))
    rw [if_pos hm']
    linarith only [mul_le_mul_of_nonneg_left hdiv hmpos]
  · have hdiv : (1:ℝ) ≤ ((n/m:ℕ):ℝ) := by exact_mod_cast Nat.div_pos hmn hm0
    rw [if_neg hm', Nat.div_eq_of_lt (by omega : h < m),
      Nat.div_eq_of_lt (by omega : n-h < m), Nat.cast_zero]
    linarith only [mul_le_mul_of_nonneg_left hdiv hmpos]

lemma psi_nat_small (n : ℕ) : Chebyshev.psi n ≤ 1.42 * (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · rw [Chebyshev.psi_eq_zero_of_lt_two (by exact_mod_cast h)]
      positivity
    let j := n/2
    have hj : j ≤ n-j := by dsimp [j]; omega
    have hj' : j ≤ n := by omega
    have hlt : n-j < n := by dsimp [j]; omega
    have choose : n.choose j ≤ 2 ^ (2*j) := by
      have hh := Nat.choose_succ_le_two_pow (n-1) j
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
      exact hh.trans (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
    have cpos : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj'
    have hlog := Real.log_le_log cpos (show (n.choose j : ℝ) ≤ (2:ℝ)^(2*j) by
      exact_mod_cast choose)
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
    have step := psi_choose hj
    have ihsmall := ih (n-j) hlt
    rw [Nat.cast_sub hj'] at ihsmall step
    have h2 : log 2 ≤ 0.71 := by linarith [Real.log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) j), hlog, ihsmall, step]

theorem psi_small (x : ℝ) (hx : 0 ≤ x) : Chebyshev.psi x ≤ 1.42 * x := by
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  exact (psi_nat_small ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))

end Mert

/-! ## Coefficients and step functions -/

namespace Mert
structure Coeff where
  d : ℕ
  p : ℕ
  m : ℕ
structure Cut where
  t : ℕ
  p : ℕ
  m : ℕ
def AA : List Coeff := [
  ⟨1, 9999999999999, 0⟩,
  ⟨2, 0, 5000000000000⟩,
  ⟨3, 0, 3333333333333⟩,
  ⟨5, 0, 2000000000000⟩,
  ⟨6, 1666666666667, 0⟩,
  ⟨7, 0, 1428571428571⟩,
  ⟨10, 1000000000000, 0⟩,
  ⟨11, 0, 909090909091⟩,
  ⟨13, 0, 769230769231⟩,
  ⟨14, 714285714286, 0⟩,
  ⟨15, 666666666667, 0⟩,
  ⟨17, 0, 588235294118⟩,
  ⟨19, 0, 526315789474⟩,
  ⟨21, 476190476190, 0⟩,
  ⟨22, 454545454545, 0⟩,
  ⟨23, 0, 434782608696⟩,
  ⟨26, 384615384615, 0⟩,
  ⟨29, 0, 344827586207⟩,
  ⟨30, 0, 333333333333⟩,
  ⟨31, 0, 322580645161⟩,
  ⟨33, 303030303030, 0⟩,
  ⟨34, 294117647059, 0⟩,
  ⟨35, 285714285714, 0⟩,
  ⟨37, 0, 270270270270⟩,
  ⟨38, 263157894737, 0⟩,
  ⟨39, 256410256410, 0⟩,
  ⟨41, 0, 243902439024⟩,
  ⟨42, 0, 238095238095⟩,
  ⟨43, 0, 232558139535⟩,
  ⟨46, 217391304348, 0⟩,
  ⟨47, 0, 212765957447⟩,
  ⟨51, 196078431373, 0⟩,
  ⟨53, 0, 188679245283⟩,
  ⟨55, 181818181818, 0⟩,
  ⟨57, 172022981140, 0⟩,
  ⟨58, 172471684889, 0⟩,
  ⟨59, 0, 166133801858⟩,
  ⟨60, 0, 3247634269⟩,
  ⟨61, 0, 160686791961⟩,
  ⟨62, 161290322581, 0⟩,
  ⟨65, 150844552477, 0⟩,
  ⟨66, 0, 151470351495⟩,
  ⟨67, 0, 146296929994⟩,
  ⟨69, 142137315241, 0⟩,
  ⟨70, 0, 142857142857⟩,
  ⟨71, 0, 138054849431⟩,
  ⟨73, 0, 136986301370⟩,
  ⟨74, 135135135135, 0⟩,
  ⟨77, 127330313327, 0⟩,
  ⟨78, 0, 128172978629⟩,
  ⟨79, 0, 124074611514⟩,
  ⟨82, 121724928059, 0⟩,
  ⟨83, 0, 120255636258⟩,
  ⟨85, 115343504284, 0⟩,
  ⟨86, 118582624307, 0⟩,
  ⟨87, 114540638755, 0⟩,
  ⟨88, 0, 3412004226⟩,
  ⟨89, 0, 108545656355⟩,
  ⟨91, 109890109890, 0⟩,
  ⟨93, 100662066550, 0⟩,
  ⟨94, 106455239936, 0⟩,
  ⟨95, 42845586362, 0⟩,
  ⟨97, 0, 99993325873⟩,
  ⟨98, 0, 358462563⟩,
  ⟨101, 0, 94083544786⟩,
  ⟨102, 0, 101674909164⟩,
  ⟨103, 0, 31908910946⟩,
  ⟨105, 0, 95238095238⟩,
  ⟨106, 48955410837, 0⟩,
  ⟨107, 0, 48073732121⟩,
  ⟨109, 0, 91743119266⟩,
  ⟨110, 0, 90909090909⟩,
  ⟨111, 90090090090, 0⟩,
  ⟨113, 0, 88495575221⟩,
  ⟨114, 0, 86011490570⟩,
  ⟨115, 86956521739, 0⟩,
  ⟨116, 0, 28945893⟩,
  ⟨118, 75614673610, 0⟩,
  ⟨119, 45370337259, 0⟩,
  ⟨120, 47739320640, 0⟩,
  ⟨122, 80343395980, 0⟩,
  ⟨123, 27160634197, 0⟩,
  ⟨124, 5776858874, 0⟩,
  ⟨126, 0, 231118685⟩,
  ⟨127, 0, 30145718858⟩,
  ⟨129, 2895911982, 0⟩,
  ⟨130, 0, 74852631445⟩,
  ⟨131, 0, 2282054793⟩,
  ⟨132, 0, 22400010⟩,
  ⟨133, 22745945448, 0⟩,
  ⟨134, 72286555795, 0⟩,
  ⟨135, 0, 9054668262⟩,
  ⟨136, 0, 8451988002⟩,
  ⟨137, 0, 2978439714⟩,
  ⟨138, 0, 77620244304⟩,
  ⟨139, 0, 64594530433⟩,
  ⟨141, 70921985816, 0⟩,
  ⟨142, 69027424716, 0⟩,
  ⟨143, 24641783275, 0⟩,
  ⟨144, 45288286655, 0⟩,
  ⟨145, 2519963665, 0⟩,
  ⟨146, 69830980623, 0⟩,
  ⟨149, 0, 2006370321⟩,
  ⟨151, 0, 66225165563⟩,
  ⟨152, 0, 10536733808⟩,
  ⟨154, 0, 53128422856⟩,
  ⟨155, 3034442241, 0⟩,
  ⟨156, 0, 324520623⟩,
  ⟨157, 0, 1904134891⟩,
  ⟨158, 34404853840, 0⟩,
  ⟨159, 40361273472, 0⟩,
  ⟨160, 21111058906, 0⟩,
  ⟨161, 31649353326, 0⟩,
  ⟨163, 0, 1834044036⟩,
  ⟨165, 0, 68262517391⟩,
  ⟨166, 9807295957, 0⟩,
  ⟨167, 0, 1790114837⟩,
  ⟨169, 0, 19202557393⟩,
  ⟨170, 0, 38469194749⟩,
  ⟨172, 0, 41646548⟩,
  ⟨173, 0, 57775060479⟩,
  ⟨174, 0, 57289616639⟩,
  ⟨175, 9365493458, 0⟩,
  ⟨176, 1653089721, 0⟩,
  ⟨177, 53629630658, 0⟩,
  ⟨180, 0, 17789239320⟩,
  ⟨181, 0, 36477465163⟩,
  ⟨182, 0, 54994545333⟩,
  ⟨183, 53464888305, 0⟩,
  ⟨185, 3627728000, 0⟩,
  ⟨187, 436859643, 0⟩,
  ⟨190, 0, 28025271681⟩,
  ⟨191, 0, 3142198766⟩,
  ⟨192, 0, 41601174523⟩,
  ⟨193, 0, 138747007⟩,
  ⟨195, 0, 528542138⟩,
  ⟨197, 0, 50510149530⟩,
  ⟨198, 0, 56766923⟩,
  ⟨199, 0, 50292671529⟩,
  ⟨200, 0, 41003155⟩,
  ⟨201, 48725046148, 0⟩,
  ⟨202, 47001575182, 0⟩,
  ⟨203, 49221280623, 0⟩,
  ⟨204, 1778431941, 0⟩,
  ⟨205, 48741455675, 0⟩,
  ⟨207, 16769673826, 0⟩,
  ⟨209, 47464028908, 0⟩,
  ⟨210, 496939046, 0⟩,
  ⟨212, 22655602960, 0⟩,
  ⟨213, 45982121351, 0⟩,
  ⟨215, 29753550387, 0⟩,
  ⟨217, 2545694863, 0⟩,
  ⟨218, 45713515435, 0⟩,
  ⟨221, 25003629058, 0⟩,
  ⟨222, 0, 44405156612⟩,
  ⟨223, 0, 26635902345⟩,
  ⟨224, 0, 15236950659⟩,
  ⟨225, 0, 312173778⟩,
  ⟨226, 44092940960, 0⟩,
  ⟨227, 0, 11296320156⟩,
  ⟨228, 0, 582705614⟩,
  ⟨230, 0, 39944964302⟩,
  ⟨231, 0, 18181652775⟩,
  ⟨235, 23142263390, 0⟩,
  ⟨238, 0, 16403921465⟩,
  ⟨239, 0, 35197203886⟩,
  ⟨240, 0, 11166528024⟩,
  ⟨242, 0, 36333162⟩,
  ⟨243, 0, 36035349⟩,
  ⟨244, 0, 35741183⟩,
  ⟨245, 0, 35450604⟩,
  ⟨246, 0, 13540050169⟩,
  ⟨247, 16596753632, 0⟩,
  ⟨248, 20931167095, 0⟩,
  ⟨252, 0, 61771563⟩,
  ⟨255, 0, 11520614530⟩,
  ⟨257, 0, 11116598050⟩,
  ⟨258, 0, 2247782122⟩,
  ⟨261, 0, 878255148⟩,
  ⟨263, 0, 162820838⟩,
  ⟨264, 0, 7712025192⟩,
  ⟨266, 0, 5636234671⟩,
  ⟨267, 33556589778, 0⟩,
  ⟨268, 305011650, 0⟩,
  ⟨271, 0, 5901459977⟩,
  ⟨273, 0, 20259886179⟩,
  ⟨275, 0, 36140192398⟩,
  ⟨276, 4259925080, 0⟩,
  ⟨278, 2149271860, 0⟩,
  ⟨279, 0, 3554479997⟩,
  ⟨281, 0, 125202793⟩,
  ⟨282, 0, 53880501560⟩,
  ⟨283, 0, 17199061609⟩,
  ⟨284, 0, 128034997⟩,
  ⟨285, 0, 13725878698⟩,
  ⟨286, 0, 12447145295⟩,
  ⟨287, 11825525565, 0⟩,
  ⟨290, 0, 1394360909⟩,
  ⟨293, 0, 1830889060⟩,
  ⟨295, 32873109387, 0⟩,
  ⟨298, 886878538, 0⟩,
  ⟨299, 33329284808, 0⟩,
  ⟨300, 534763258, 0⟩,
  ⟨301, 33108587790, 0⟩,
  ⟨302, 14927321323, 0⟩,
  ⟨303, 26187308909, 0⟩,
  ⟨313, 0, 32006220866⟩,
  ⟨317, 0, 17192588437⟩,
  ⟨318, 0, 5154724538⟩,
  ⟨319, 20590025627, 0⟩,
  ⟨323, 0, 20462662193⟩,
  ⟨324, 0, 107321478⟩,
  ⟨328, 16202610428, 0⟩,
  ⟨330, 4210567447, 0⟩,
  ⟨331, 0, 16921540139⟩,
  ⟨332, 25034603481, 0⟩,
  ⟨334, 9950201923, 0⟩,
  ⟨335, 29118481459, 0⟩,
  ⟨336, 10167446885, 0⟩,
  ⟨339, 0, 17294425⟩,
  ⟨342, 270048563, 0⟩,
  ⟨343, 268478513, 0⟩,
  ⟨346, 12366901122, 0⟩,
  ⟨354, 0, 5959522084⟩,
  ⟨359, 4727084387, 0⟩,
  ⟨362, 13416593665, 0⟩,
  ⟨367, 0, 22203008786⟩,
  ⟨368, 0, 76316371⟩,
  ⟨369, 0, 9252116940⟩,
  ⟨370, 0, 2294081714⟩,
  ⟨383, 0, 11472826639⟩,
  ⟨385, 0, 4805306372⟩,
  ⟨387, 23959893941, 0⟩,
  ⟨391, 25507834747, 0⟩,
  ⟨392, 22346903, 0⟩,
  ⟨394, 25338875402, 0⟩,
  ⟨401, 0, 7123940578⟩,
  ⟨402, 0, 24139187716⟩,
  ⟨406, 0, 19557304735⟩,
  ⟨407, 0, 59697668⟩,
  ⟨413, 0, 3170000155⟩,
  ⟨415, 21827981597, 0⟩,
  ⟨416, 6269936578, 0⟩,
  ⟨426, 0, 22644560019⟩,
  ⟨429, 0, 16797403963⟩,
  ⟨431, 0, 3809313558⟩,
  ⟨432, 0, 6605259408⟩,
  ⟨433, 0, 23149834254⟩,
  ⟨434, 0, 1327739919⟩,
  ⟨435, 0, 814250579⟩,
  ⟨439, 0, 1876223152⟩,
  ⟨440, 0, 7808653399⟩,
  ⟨444, 0, 386818592⟩,
  ⟨445, 17015397193, 0⟩,
  ⟨448, 5504021485, 0⟩,
  ⟨450, 44891368, 0⟩,
  ⟨461, 0, 14303877691⟩,
  ⟨463, 0, 16236636063⟩,
  ⟨464, 0, 104593674⟩,
  ⟨467, 0, 21362893076⟩,
  ⟨469, 9109656683, 0⟩,
  ⟨471, 533200551, 0⟩,
  ⟨472, 1761974973, 0⟩,
  ⟨473, 21040993698, 0⟩,
  ⟨474, 9110585767, 0⟩,
  ⟨481, 3541149500, 0⟩,
  ⟨491, 0, 14098263814⟩,
  ⟨492, 0, 75457071⟩,
  ⟨503, 0, 1199569363⟩,
  ⟨505, 12669514065, 0⟩,
  ⟨511, 19397297421, 0⟩,
  ⟨513, 293928169, 0⟩,
  ⟨514, 5473046745, 0⟩,
  ⟨515, 6242136509, 0⟩,
  ⟨525, 0, 2715070473⟩,
  ⟨531, 0, 27618298525⟩,
  ⟨543, 12114436740, 0⟩,
  ⟨544, 2544164427, 0⟩,
  ⟨551, 12555599558, 0⟩,
  ⟨553, 7802030132, 0⟩,
  ⟨556, 14156552890, 0⟩,
  ⟨566, 8537810719, 0⟩,
  ⟨567, 5729865983, 0⟩,
  ⟨568, 2990472872, 0⟩,
  ⟨569, 10202129, 0⟩,
  ⟨570, 16265824083, 0⟩,
  ⟨573, 999213626, 0⟩,
  ⟨595, 0, 18687746531⟩,
  ⟨596, 0, 7131023992⟩,
  ⟨599, 0, 9637445561⟩,
  ⟨600, 0, 50685417975⟩]
def TT : List Cut := [
  ⟨1, 10000000, 10000000⟩,
  ⟨57, 198100000000, 0⟩,
  ⟨88, 141330000000, 0⟩,
  ⟨93, 305860000000, 0⟩,
  ⟨95, 5998880000000, 0⟩,
  ⟨96, 69210000000, 0⟩,
  ⟨129, 2987670000000, 0⟩,
  ⟨175, 0, 1648320000000⟩,
  ⟨217, 7004230000000, 0⟩,
  ⟨218, 111240000000, 0⟩,
  ⟨219, 10122450000000, 0⟩,
  ⟨220, 122450000000, 0⟩,
  ⟨221, 4616890000000, 0⟩,
  ⟨241, 0, 488290000000⟩,
  ⟨271, 0, 4847690000000⟩,
  ⟨273, 0, 3378850000000⟩,
  ⟨330, 10000000, 0⟩,
  ⟨442, 0, 1228350000000⟩,
  ⟨443, 0, 10048730000000⟩,
  ⟨444, 0, 18990000000⟩,
  ⟨449, 0, 907910000000⟩,
  ⟨546, 4246610000000, 0⟩,
  ⟨550, 574370000000, 0⟩,
  ⟨551, 3153700000000, 0⟩,
  ⟨553, 5368360000000, 0⟩,
  ⟨554, 81260000000, 0⟩,
  ⟨656, 0, 5073020000000⟩,
  ⟨659, 0, 102540000000⟩,
  ⟨803, 10000000, 0⟩,
  ⟨927, 390940000000, 0⟩,
  ⟨928, 97610000000, 0⟩,
  ⟨990, 4597790000000, 0⟩,
  ⟨1049, 0, 8002550000000⟩,
  ⟨1051, 0, 377060000000⟩,
  ⟨1053, 0, 25770000000⟩,
  ⟨1054, 0, 34300000000⟩,
  ⟨1055, 0, 34300000000⟩,
  ⟨1105, 0, 3363070000000⟩,
  ⟨1273, 889220000000, 0⟩,
  ⟨1274, 84260000000, 0⟩,
  ⟨1391, 4392360000000, 0⟩,
  ⟨1392, 91840000000, 0⟩,
  ⟨1393, 10055370000000, 0⟩,
  ⟨1394, 65700000000, 0⟩,
  ⟨1395, 1207770000000, 0⟩,
  ⟨1396, 47980000000, 0⟩,
  ⟨1397, 3879220000000, 0⟩,
  ⟨1398, 50720000000, 0⟩,
  ⟨1403, 8389140000000, 0⟩,
  ⟨1404, 104660000000, 0⟩,
  ⟨1405, 91760000000, 0⟩,
  ⟨1406, 56570000000, 0⟩,
  ⟨1415, 868690000000, 0⟩,
  ⟨1417, 2775280000000, 0⟩,
  ⟨1418, 58710000000, 0⟩,
  ⟨1511, 0, 10000000⟩,
  ⟨2383, 0, 10000000⟩,
  ⟨2651, 10000000, 0⟩,
  ⟨3361, 0, 1674540000000⟩,
  ⟨3371, 0, 994580000000⟩,
  ⟨3373, 0, 9992830000000⟩,
  ⟨3374, 0, 15480000000⟩,
  ⟨3540, 0, 8040450000000⟩,
  ⟨3541, 0, 10019850000000⟩,
  ⟨3542, 0, 6739950000000⟩,
  ⟨3543, 0, 21750000000⟩,
  ⟨3544, 0, 21750000000⟩,
  ⟨3545, 0, 21750000000⟩,
  ⟨3546, 0, 54780000000⟩,
  ⟨3547, 0, 10024570000000⟩,
  ⟨3548, 0, 24580000000⟩,
  ⟨3549, 0, 1248740000000⟩,
  ⟨3550, 0, 24930000000⟩,
  ⟨5634, 9991150000000, 0⟩,
  ⟨9605, 1939670000000, 0⟩,
  ⟨9606, 9910000000, 0⟩,
  ⟨9607, 9920000000, 0⟩,
  ⟨9608, 9910000000, 0⟩,
  ⟨9609, 9910000000, 0⟩,
  ⟨9612, 260290000000, 0⟩,
  ⟨28259, 4500840000000, 0⟩,
  ⟨28260, 3448390000000, 0⟩,
  ⟨28268, 431320000000, 0⟩,
  ⟨28269, 3670000000, 0⟩,
  ⟨28270, 47500000000, 0⟩,
  ⟨28271, 3680000000, 0⟩,
  ⟨50001, 748035600000000, 763499700000000⟩]
noncomputable def Coeff.b (c : Coeff) : ℝ := ((c.p : ℝ) - c.m) / 10000000000000
noncomputable def G (x : ℝ) : ℝ := (AA.map fun c => c.b * H (x / c.d)).sum
noncomputable def C : ℝ := -(AA.map fun c => c.b * Real.log (c.d:ℝ)).sum
noncomputable def E (v : Cut → ℕ) (x : ℝ) : ℝ :=
  (TT.map fun z => if (z.t:ℝ) ≤ x then (v z:ℝ) / 10000000000000 else 0).sum
end Mert

namespace Mert
noncomputable def Q : ℝ := (AA.map fun c => c.b * Real.log (c.d:ℝ)^2 / 2).sum
noncomputable def err (x : ℝ) : ℝ := (AA.map fun c => ((c.d:ℝ) * |c.b|) * (Real.log x - Real.log c.d)).sum
end Mert

namespace Mert
set_option maxRecDepth 4096 in
theorem AA_bounds : ∀ c ∈ AA, 1 ≤ c.d ∧ c.d ≤ 600 := by decide +kernel

set_option maxRecDepth 4096 in
theorem TT_bounds : ∀ z ∈ TT, 1 ≤ z.t ∧ z.t ≤ 50001 := by decide +kernel

set_option maxRecDepth 4096 in
theorem AA_parts : (AA.map Coeff.p).sum = (AA.map Coeff.m).sum := by decide +kernel

set_option maxRecDepth 4096 in
theorem AA_weight : (AA.map fun c => c.d * (c.p + c.m)).sum ≤ 1669600000000000 :=
  by decide +kernel

set_option maxRecDepth 4096 in
theorem TT_parts : (TT.map Cut.p).sum = 852000000000000 ∧
    (TT.map Cut.m).sum = 852000000000000 := by decide +kernel

theorem AA_total : (AA.map Coeff.b).sum = 0 := by
  have h (A : List Coeff) : (A.map Coeff.b).sum =
      ((A.map Coeff.p).sum - ((A.map Coeff.m).sum : ℝ)) / 10000000000000 := by
    induction A with
    | nil => simp
    | cons c A ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, Coeff.b]
      ring
  rw [h, AA_parts, sub_self, zero_div]

theorem Z_bound : (AA.map fun c => (c.d:ℝ) * |c.b|).sum ≤ 166.96 := by
  have h (A : List Coeff) : (A.map fun c => (c.d:ℝ) * |c.b|).sum ≤
      (↑((A.map fun c => c.d * (c.p + c.m)).sum : ℕ) : ℝ) / 10000000000000 := by
    induction A with
    | nil => simp
    | cons c A ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
      rw [add_div]
      apply add_le_add _ ih
      rw [Coeff.b, abs_div, abs_of_pos (show (0:ℝ)<10000000000000 by norm_num),
          mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [Nat.abs_cast] using abs_sub ((c.p:ℝ)) c.m
  refine (h AA).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  rw [show (166.96:ℝ) * 10000000000000 = 1669600000000000 by norm_num]
  exact_mod_cast AA_weight

theorem mass_aux (T : List Cut) (v : Cut → ℕ) (ht : ∀ z ∈ T, 1 ≤ z.t) :
    (T.map (fun z => ((v z:ℝ) / 10000000000000) / z.t)).sum ≤
      (↑((T.map fun z => v z / z.t + 1).sum : ℕ) : ℝ) / 10000000000000 := by
  induction T with
  | nil => simp
  | cons z T ih =>
    have hz := ht z (by simp)
    have hlt : v z < (v z / z.t + 1) * z.t := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (v z / z.t)]
      have hl := Nat.mod_lt (v z) hz
      have he := Nat.mod_add_div (v z) z.t
      omega
    have hr : (v z:ℝ) ≤ (↑(v z / z.t + 1 : ℕ):ℝ) * z.t := by exact_mod_cast hlt.le
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [add_div]
    refine add_le_add ?_ (ih fun t th => ht t (by simp [th]))
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [div_le_iff₀ (show (0:ℝ)<z.t by exact_mod_cast hz)]
    simpa only [Nat.cast_add] using hr

set_option maxRecDepth 4096 in
theorem massP : (TT.map fun z => ((z.p:ℝ) / 10000000000000) / z.t).sum ≤ 0.0267 := by
  refine (mass_aux TT Cut.p (fun z hz => (TT_bounds z hz).1)).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  rw [show (0.0267:ℝ) * 10000000000000 = 267000000000 by norm_num]
  exact_mod_cast (show (TT.map fun z => z.p / z.t + 1).sum ≤ 267000000000 by decide +kernel)

set_option maxRecDepth 4096 in
theorem massM : (TT.map fun z => ((z.m:ℝ) / 10000000000000) / z.t).sum ≤ 0.0118 := by
  refine (mass_aux TT Cut.m (fun z hz => (TT_bounds z hz).1)).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  rw [show (0.0118:ℝ) * 10000000000000 = 118000000000 by norm_num]
  exact_mod_cast (show (TT.map fun z => z.m / z.t + 1).sum ≤ 118000000000 by decide +kernel)

def cutNat (v : Cut → ℕ) (k : ℕ) : ℕ :=
  (TT.map fun z => if z.t ≤ k then v z else 0).sum

theorem E_eq (v : Cut → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    E v x = (cutNat v ⌊x⌋₊:ℝ) / 10000000000000 := by
  unfold E cutNat
  suffices h : ∀ T : List Cut, (T.map fun z => if (z.t:ℝ) ≤ x then
      (v z:ℝ)/10000000000000 else 0).sum =
      (↑((T.map fun z => if z.t ≤ ⌊x⌋₊ then v z else 0).sum:ℕ):ℝ)/10000000000000 from h TT
  intro T
  induction T with
  | nil => simp
  | cons z T ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.le_floor_iff hx, ih]
    rw [add_div]
    split <;> simp_all only [Nat.cast_zero,zero_div]

theorem Efull {x : ℝ} (hx : 50001 ≤ x) : E Cut.p x = 85.2 ∧ E Cut.m x = 85.2 := by
  have hx0 : 0 ≤ x := by linarith
  have he (v : Cut → ℕ) : cutNat v ⌊x⌋₊ = (TT.map v).sum := by
    unfold cutNat
    congr 1
    apply List.map_congr_left
    intro z hz
    rw [if_pos ((TT_bounds z hz).2.trans ((Nat.le_floor_iff hx0).mpr (by norm_cast)))]
  rw [E_eq Cut.p hx0, E_eq Cut.m hx0, he, he, TT_parts.1, TT_parts.2]
  norm_num
end Mert

/-! ## Transforming the logarithmic sums -/

/-! Summing a finite step function against the von Mangoldt function. -/

namespace Mert
open Finset Chebyshev ArithmeticFunction

private theorem weighted_cut (x t h : ℝ) (hx : 0 ≤ x) (ht : 1 ≤ t) :
    (∑ m ∈ Icc 1 ⌊x⌋₊, vonMangoldt m * (if t ≤ x / m then h else 0)) =
      psi (x / t) * h := by
  have ht0 : 0 < t := by linarith
  have hf : (Icc 1 ⌊x⌋₊).filter (fun m : ℕ => t ≤ x / (m : ℝ)) = Icc 1 ⌊x / t⌋₊ := by
    ext m
    simp only [mem_filter, mem_Icc]
    by_cases hm : 0 < m
    · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hxt : x / t ≤ x := div_le_self hx ht
      rw [le_div_iff₀ hm', mul_comm t, ← le_div_iff₀ ht0,
        ← Nat.le_floor_iff (div_nonneg hx ht0.le)]
      have := Nat.floor_mono hxt
      omega
    · omega
  unfold psi
  rw [← Icc_add_one_left_eq_Ioc, zero_add, ← hf, Finset.sum_mul, Finset.sum_filter]
  simp only [mul_ite, mul_zero]

private theorem weighted_list (v : Cut → ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hpsi : ∀ y : ℝ, 0 ≤ y → psi y ≤ 1.42 * y)
    (T : List Cut) (hb : ∀ z ∈ T, 1 ≤ z.t) :
    (∑ m ∈ Icc 1 ⌊x⌋₊, vonMangoldt m *
      (T.map fun z => if (z.t : ℝ) ≤ x / m then (v z : ℝ) / 10000000000000 else 0).sum)
      ≤ 1.42 * x * (T.map fun z => ((v z : ℝ) / 10000000000000) / z.t).sum := by
  induction T with
  | nil => simp
  | cons z T ih =>
    have ht : (1 : ℝ) ≤ z.t := by exact_mod_cast hb z List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    refine add_le_add ?_ (ih (fun u hu => hb u (List.mem_cons_of_mem _ hu)))
    rw [weighted_cut _ _ _ hx ht]
    have h := hpsi (x / z.t) (div_nonneg hx (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

theorem weighted (v : Cut → ℕ) (x : ℝ) (hx : 1 ≤ x)
    (hb : ∀ z ∈ TT, 1 ≤ z.t ∧ z.t ≤ 50001)
    (hpsi : ∀ x : ℝ, 0 ≤ x → Chebyshev.psi x ≤ 1.42 * x) :
    (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m * E v (x/m)) ≤
      1.42 * x * (TT.map fun z => ((v z : ℝ) / 10000000000000) / z.t).sum :=
  weighted_list v x (zero_le_one.trans hx) hpsi TT (fun z hz => (hb z hz).1)

end Mert

namespace Mert
open Real Finset

private theorem abs_accumulate {α : Type} (l : List α) (f g h : α → ℝ)
    (hh : ∀ a ∈ l, |f a - g a| ≤ h a) :
    |(l.map f).sum - (l.map g).sum| ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.forall_mem_cons] at hh
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add hh.1 (ih hh.2))

private theorem sum_linear {α : Type} (l : List α) (f g h : α → ℝ) (u v : ℝ) :
    (l.map fun c => f c * u - g c * v + h c).sum =
      (l.map f).sum * u - (l.map g).sum * v + (l.map h).sum := by
  induction l with
  | nil => simp
  | cons c t ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem sum_scale {α : Type} (l : List α) (f : α → ℝ) (v : ℝ) :
    (l.map fun c => v * f c).sum = v * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons c t ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

private theorem large_error {x : ℝ} (hx : 50001 ≤ x) :
    x * |C - G x| ≤ 85.2 := by
  obtain ⟨a, ha⟩ := Hest
  let f := fun c : Coeff => c.b * H (x / c.d)
  let g := fun c : Coeff => c.b * (log x + a) - c.b * log c.d * 1 + (0:ℝ)
  let h := fun c : Coeff => 0.51 / x * ((c.d:ℝ) * |c.b|)
  have hp : 0 < x := by linarith
  have he : |(AA.map f).sum - (AA.map g).sum| ≤ (AA.map h).sum := by
    apply abs_accumulate
    intro c hc
    obtain ⟨hc1, hc2⟩ := AA_bounds c hc
    have hd : (0 : ℝ) < c.d := by exact_mod_cast hc1
    have hd' : (c.d:ℝ) ≤ 600 := by exact_mod_cast hc2
    have he := ha (x / c.d) ((le_div_iff₀ hd).mpr (by linarith))
    rw [log_div hp.ne' hd.ne'] at he
    change |c.b * H (x / c.d) - (c.b * (log x + a) - c.b * log c.d * 1 + 0)| ≤
      0.51 / x * (c.d * |c.b|)
    rw [show c.b * H (x / c.d) - (c.b * (log x + a) - c.b * log c.d * 1 + 0) =
      c.b * (H (x / c.d) - (log x - log c.d) - a) by ring, abs_mul]
    refine (mul_le_mul_of_nonneg_left he (abs_nonneg c.b)).trans_eq ?_
    field_simp
  have eg : (AA.map g).sum = C := by
    unfold g
    rw [sum_linear AA Coeff.b (fun c => c.b * log c.d) (fun _ => 0), AA_total]
    simp [C]
  have eh : (AA.map h).sum ≤ 0.51 / x * 166.96 := by
    rw [show (AA.map h).sum = _ from sum_scale AA (fun c => (c.d:ℝ) * |c.b|) (0.51 / x)]
    exact mul_le_mul_of_nonneg_left Z_bound (by positivity)
  rw [eg, abs_sub_comm] at he
  refine (mul_le_mul_of_nonneg_left (he.trans eh) hp.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  norm_num

theorem universal_envelope
    (henv : ∀ {y : ℝ}, 1 ≤ y → y < 50001 →
      y * (C - G y) ≤ E Cut.p y ∧ y * (G y - C) ≤ E Cut.m y)
    {x : ℝ} (hx : 1 ≤ x) :
    x * (C - G x) ≤ E Cut.p x ∧ x * (G x - C) ≤ E Cut.m x := by
  rcases lt_or_ge x 50001 with h | h
  · exact henv hx h
  obtain ⟨e, f⟩ := Efull h
  rw [e, f]
  have hs := large_error h
  have hp : 0 ≤ x := by linarith
  rw [← abs_of_nonneg hp, ← abs_mul, abs_of_nonneg hp] at hs
  constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2]

private theorem ratio_mono {y z : ℝ} (hy : 500 ≤ y) (hz : y ≤ z) :
    log z / z ≤ log y / y := by
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have hy1 : 1 ≤ log y := by
    have := log_le_log (exp_pos 1) (show exp 1 ≤ y by linarith [exp_one_lt_d9])
    simpa using this
  have hl := log_le_sub_one_of_pos (div_pos hz0 hy0)
  rw [log_div hz0.ne' hy0.ne', le_sub_iff_add_le, le_div_iff₀'] at hl
  · rw [div_le_div_iff₀ hz0 hy0]
    nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hy1)]
  · exact hy0

noncomputable def combined (x : ℝ) : ℝ := (AA.map fun c => c.b * S (x / c.d)).sum

theorem combined_estimate {x : ℝ} (hx : 300000 ≤ x) :
    |combined x - (C * log x + Q)| ≤ 1.002 / 300000 * err 300000 := by
  obtain ⟨a, ha⟩ := Sest
  let f := fun c : Coeff => c.b * S (x / c.d)
  let g := fun c : Coeff => c.b * ((log x)^2/2 + a) -
    (c.b * log (c.d:ℝ)) * log x + c.b * log (c.d:ℝ)^2 / 2
  let h := fun c : Coeff => 1.002 / 300000 *
    (((c.d:ℝ) * |c.b|) * (log 300000 - log c.d))
  have hp : 0 < x := by linarith
  have he : |(AA.map f).sum - (AA.map g).sum| ≤ (AA.map h).sum := by
    apply abs_accumulate
    intro c hc
    obtain ⟨hc1, hc2⟩ := AA_bounds c hc
    have hd : (0 : ℝ) < c.d := by exact_mod_cast hc1
    have hd' : (c.d:ℝ) ≤ 600 := by exact_mod_cast hc2
    have hd0 : 500 ≤ 300000 / (c.d:ℝ) := (le_div_iff₀ hd).mpr (by linarith)
    have hxy : 300000 / (c.d:ℝ) ≤ x / c.d := div_le_div_of_nonneg_right hx hd.le
    have hh := ha (x / c.d) (hd0.trans hxy)
    rw [mul_div_assoc] at hh
    have hi := hh.trans (mul_le_mul_of_nonneg_left (ratio_mono hd0 hxy) (by norm_num))
    rw [log_div hp.ne' hd.ne',log_div (by norm_num : (300000:ℝ) ≠ 0) hd.ne'] at hi
    have eq : f c - g c = c.b * (S (x/c.d) - (log x - log c.d)^2/2 - a) := by
      unfold f g
      ring
    rw [eq, abs_mul]
    refine (mul_le_mul_of_nonneg_left hi (abs_nonneg c.b)).trans_eq ?_
    unfold h
    field_simp
  have eg : (AA.map g).sum = C * log x + Q := by
    unfold g
    rw [sum_linear AA Coeff.b (fun c => c.b * log c.d)
       (fun c => c.b * log (c.d:ℝ)^2/2), AA_total]
    simp [C,Q]
  rw [eg] at he
  refine he.trans_eq ?_
  exact sum_scale AA (fun c => ((c.d:ℝ) * |c.b|) * (log 300000 - log c.d)) _
end Mert

namespace Mert
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

/-- In the harmonic transform the order of the coefficient sum and the
von Mangoldt sum can be reversed, with a single cutoff for every divisor. -/
private theorem swap_series (x : ℝ) (A : List Coeff) :
    (A.map fun c => c.b * S (x/c.d)).sum =
    ∑ m ∈ Icc 1 ⌊x⌋₊, vonMangoldt m / (m:ℝ) *
      (A.map fun c => c.b * H (x/m/c.d)).sum := by
  induction A with
  | nil => simp
  | cons c A ih =>
    have he : S (x/c.d) = ∑ m ∈ Icc 1 ⌊x⌋₊, vonMangoldt m / (m:ℝ) * H (x/m/c.d) := by
      have hw := von_weight (fun k => 1 / (k:ℝ)) ⌊x / c.d⌋₊ ⌊x⌋₊ (by
        rw [Nat.floor_div_natCast]
        exact Nat.div_le_self _ _)
      unfold S H
      simp only [mul_one_div] at hw
      rw [hw]
      refine sum_congr rfl fun m _ => ?_
      rw [Nat.floor_div_natCast, Nat.floor_div_natCast, Nat.floor_div_natCast,
        Nat.div_right_comm ⌊x⌋₊ m c.d, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih, he]
    rw [add_left_inj, mul_sum]
    exact sum_congr rfl fun m _ => mul_left_comm _ _ _

private theorem weighted_bound (x : ℝ) (hx : 1 ≤ x) (v : Cut → ℕ)
    (u : ℝ) (h : (TT.map fun z => ((v z:ℝ) / 10000000000000) / z.t).sum ≤ u)
    (f : ℝ → ℝ) (hf : ∀ t : ℝ, 1 ≤ t → t * f t ≤ E v t) :
    (∑ m ∈ Icc 1 ⌊x⌋₊, vonMangoldt m / (m:ℝ) * f (x/m)) ≤ 1.42 * u := by
  have hp : 0 < x := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  calc
    _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, vonMangoldt m * E v (x/m) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hm
      have hm0 : (0:ℝ) < m := by exact_mod_cast hl
      rw [show x * (vonMangoldt m / (m:ℝ) * f (x/m)) =
        vonMangoldt m * (x / m * f (x/m)) by ring]
      exact mul_le_mul_of_nonneg_left (hf _ ((one_le_div hm0).mpr
        (Nat.le_floor_iff hp.le |>.mp hu))) vonMangoldt_nonneg
    _ ≤ _ := (weighted v x hx TT_bounds psi_small).trans
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

theorem main_bound
    (hc : (0.999999999 ≤ C ∧ C ≤ 1.000000001) ∧
      (-0.00233 ≤ Q + C * 0.57722 ∧ Q + C * 0.57722 ≤ -0.00232) ∧
      1.002 / 300000 * err 300000 ≤ 0.00436)
    (henv : ∀ {y : ℝ}, 1 ≤ y → y < 50001 →
      y * (C - G y) ≤ E Cut.p y ∧ y * (G y - C) ≤ E Cut.m y)
    (x : ℝ) (hx : 300000 ≤ x) :
    -0.024 ≤ M x - log x + 0.57722 ∧ M x - log x + 0.57722 ≤ 0.040 := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hi := weighted_bound x hx1 Cut.p _ massP (fun t => C - G t)
    (fun _ ht => (universal_envelope henv ht).1)
  have lo := weighted_bound x hx1 Cut.m _ massM (fun t => G t - C)
    (fun _ ht => (universal_envelope henv ht).2)
  have he : combined x = ∑ m ∈ Icc 1 ⌊x⌋₊, vonMangoldt m / (m:ℝ) * G (x/m) :=
    swap_series x AA
  simp only [mul_sub, sum_sub_distrib, ← he, ← sum_mul] at hi lo
  change M x * C - combined x ≤ _ at hi
  change combined x - M x * C ≤ _ at lo
  obtain ⟨⟨hc1,_⟩,⟨hq1,hq2⟩,he'⟩ := hc
  obtain ⟨ha,hb⟩ := abs_le.mp ((combined_estimate hx).trans he')
  have hp : 0 < C := by linarith only [hc1]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hc1,hq1,ha,lo]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hc1,hq2,hb,hi]

end Mert

/-! ## Higher powers and summation by parts -/

/-! A uniform explicit bound on the contribution from higher prime powers. -/

namespace Mert
open Finset Real ArithmeticFunction

/-- On one prime fiber, the terms are separated by a factor of at least p.
Induction from the smallest element sums the geometric majorant directly. -/
private theorem pp_fiber (p : ℕ) (hp : Nat.Prime p) (S : Finset ℕ)
    (hs : ∀ n ∈ S, IsPrimePow n ∧ n.minFac = p)
    (D : ℝ) (hd : 0 < D) (hl : ∀ n ∈ S, D ≤ n) :
    (∑ n ∈ S, vonMangoldt n / (n : ℝ)) ≤
      (p : ℝ) / (p - 1 : ℝ) * (log (p : ℝ) / D) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlog := Real.log_nonneg hp1.le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hpm : 0 < (p : ℝ) - 1 := by linarith
  induction S using Finset.induction_on_min generalizing D with
  | empty => rw [sum_empty]; positivity
  | insert a S hm ih =>
    have ha := mem_insert_self a S
    obtain ⟨hea,hpa⟩ := hs a ha
    have hda := hl a ha
    have hs' : ∀ n ∈ S, IsPrimePow n ∧ n.minFac = p :=
      fun n hn => hs n (mem_insert_of_mem hn)
    have hstep : ∀ n ∈ S, D * p ≤ (n : ℝ) := by
      intro n hn
      obtain ⟨hen,hpn⟩ := hs' n hn
      have ea := hea.minFac_pow_factorization_eq
      have en := hen.minFac_pow_factorization_eq
      rw [hpa] at ea
      rw [hpn] at en
      have hlt : p ^ a.factorization p < p ^ n.factorization p := by
        rw [ea, en]; exact hm n hn
      have hle := Nat.pow_le_pow_right hp.pos
        (Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt))
      rw [pow_succ, ea, en] at hle
      exact (mul_le_mul_of_nonneg_right hda hp0.le).trans (by exact_mod_cast hle)
    have htail := ih hs' (D * p) (mul_pos hd hp0) hstep
    rw [sum_insert (fun h => (hm a h).false), vonMangoldt_apply, if_pos hea, hpa]
    refine (add_le_add (div_le_div_of_nonneg_left hlog hd hda) htail).trans_eq ?_
    field_simp
    ring

private theorem pp_theta (N : ℕ) : Chebyshev.theta (N : ℝ) ≤ 1.4 * (N : ℝ) := by
  have h4 : Real.log 4 ≤ (1.4 : ℝ) := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
    (mul_le_mul_of_nonneg_right h4 (by positivity))

private noncomputable def pp_weight (p : ℕ) : ℝ :=
  log (p : ℝ) / (max 547 (p : ℝ))^2

private noncomputable def pp_weighted (N : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE N, pp_weight p

private theorem pp_weighted_step (N : ℕ) (hn : 547 ≤ N) :
    pp_weighted (N + 1) - Chebyshev.theta ((N + 1 : ℕ) : ℝ) / ((N : ℝ)+1)^2 =
    pp_weighted N - Chebyshev.theta (N : ℝ) / ((N : ℝ)+1)^2 := by
  rw [pp_weighted, pp_weighted, Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_succ]
  split
  · have hnot : N + 1 ∉ Nat.primesLE N := fun h => by
      have := (Nat.mem_primesLE.mp h).1; omega
    have hle : (547 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 547 ≤ N+1 by omega)
    rw [sum_insert hnot, sum_insert hnot, pp_weight, max_eq_right hle, Nat.cast_add, Nat.cast_one]
    ring
  · rfl

private theorem pp_diff (t b : ℝ) (ht : 0 < t) (hb : b ≤ 1.4*t) :
    b / t^2 - b / (t+1)^2 + 2.8 / (t+1) ≤ 2.8 / t := by
  have ht1 : 0 < t+1 := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*t+1 by linarith)]

/-- Finite partial summation, keeping the terminal theta term in the induction. -/
private theorem pp_partial (N : ℕ) (hn : 547 ≤ N) :
    pp_weighted N - Chebyshev.theta (N : ℝ) / (N : ℝ)^2 + 2.8 / N ≤ 2.8 / 547 := by
  induction N, hn using Nat.le_induction with
  | base =>
    have he : pp_weighted 547 = Chebyshev.theta (547 : ℕ) / ((547 : ℕ) : ℝ)^2 := by
      rw [pp_weighted, Chebyshev.theta_eq_sum_primesLE_log, Finset.sum_div]
      refine sum_congr rfl ?_
      intro p hp
      have hle : (p : ℝ) ≤ 547 := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
      rw [pp_weight, max_eq_left hle]; norm_num
    rw [he]; norm_num
  | succ N hn ih =>
    have ht : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hstep := pp_weighted_step N hn
    rw [Nat.cast_add, Nat.cast_one] at hstep ⊢
    linarith only [ih,hstep,pp_diff (N : ℝ) _ ht (pp_theta N)]

private theorem pp_weight_bound (N : ℕ) (hn : 547 ≤ N) : pp_weighted N ≤ 2.8/547 := by
  have ht : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : Chebyshev.theta (N : ℝ) / (N : ℝ)^2 ≤ 2.8 / (N : ℝ) := by
    field_simp
    nlinarith [pp_theta N]
  linarith only [pp_partial N hn, he]

private theorem pp_factor (p : ℕ) (hp : Nat.Prime p) :
    (p : ℝ) / (p - 1 : ℝ) * pp_weight p ≤
      1.1 * pp_weight p + if p ≤ 10 then pp_weight p else 0 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpm : 0 < (p : ℝ) - 1 := by linarith
  have hw : 0 ≤ pp_weight p := div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg _)
  by_cases hs : p ≤ 10
  · rw [if_pos hs]
    have h : (p : ℝ) / (p - 1 : ℝ) ≤ 2.1 := (div_le_iff₀ hpm).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_right h hw]
  · have hp11 : (11 : ℝ) ≤ p := by exact_mod_cast (show 11 ≤ p by omega)
    rw [if_neg hs, add_zero]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hpm).mpr (by linarith)) hw

private theorem pp_small (N : ℕ) (hn : 547 ≤ N) :
    (∑ p ∈ Nat.primesLE N, if p ≤ 10 then pp_weight p else 0) ≤ 14 / (547 : ℝ)^2 := by
  have hs : (Nat.primesLE N).filter (· ≤ 10) = Nat.primesLE 10 := by
    ext p; simp only [mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (by omega),h.2⟩,h.1⟩⟩
  rw [← sum_filter, hs]
  calc
    _ = Chebyshev.theta (10 : ℕ) / (547 : ℝ)^2 := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.sum_div]
      refine sum_congr rfl ?_
      intro p hp
      have hle : (p : ℝ) ≤ 547 := by
        have := (Nat.mem_primesLE.mp hp).1
        exact_mod_cast (show p ≤ 547 by omega)
      rw [pp_weight, max_eq_left hle]
    _ ≤ _ := by
      have h := pp_theta 10
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      norm_num at h ⊢
      exact h

private theorem pp_tail_bound (N : ℕ) (hn : 300000 ≤ N) (S : Finset ℕ)
    (hs : ∀ n ∈ S, (300000 < n ∧ n ≤ N) ∧ ¬ n.Prime ∧ IsPrimePow n) :
    (∑ n ∈ S, vonMangoldt n / (n : ℝ)) ≤ 0.006 := by
  have hm : ∀ n ∈ S, Nat.minFac n ∈ Nat.primesLE N := by
    intro n ha
    obtain ⟨⟨hl,hu⟩,_⟩ := hs n ha
    exact Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega : 0 < n)).trans hu,
      Nat.minFac_prime (by omega)⟩
  have hn' : 547 ≤ N := by omega
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N,
        (1.1 * pp_weight p + if p ≤ 10 then pp_weight p else 0) := by
      refine sum_le_sum ?_
      intro p hp
      have hprime := (Nat.mem_primesLE.mp hp).2
      refine le_trans ?_ (pp_factor p hprime)
      unfold pp_weight
      apply pp_fiber p hprime
      · intro n hn
        obtain ⟨ha,hp⟩ := mem_filter.mp hn
        exact ⟨(hs n ha).2.2, hp⟩
      · positivity
      · intro n hn
        obtain ⟨ha,hp⟩ := mem_filter.mp hn
        obtain ⟨⟨hl,_⟩,hnot,_⟩ := hs n ha
        rcases le_total (p : ℝ) 547 with hle | hge
        · rw [max_eq_left hle]
          exact_mod_cast (show 547^2 ≤ n by omega)
        · rw [max_eq_right hge, ← hp]
          exact_mod_cast Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have h := pp_weight_bound N hn'
      unfold pp_weighted at h
      linarith only [h, pp_small N hn']

private theorem pp_gap (x : ℝ) :
    M x - P x = ∑ n ∈ Ioc 0 ⌊x⌋₊,
      if ¬ n.Prime ∧ IsPrimePow n then vonMangoldt n / (n : ℝ) else 0 := by
  have he : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext n; rw [mem_Icc, mem_Ioc]; omega
  rw [M, P, he, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro n _
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  · by_cases hpp : IsPrimePow n
    · simp [hp,hpp]
    · simp [hp,hpp,vonMangoldt_apply]

/-- At every cutoff beyond 300000 the remaining higher powers contribute
at most six thousandths to the weighted prime sum. -/
theorem M_P_gap (x : ℝ) (hx : 300000 ≤ x) :
    0 ≤ (M x - P x) - (M 300000 - P 300000) ∧
    (M x - P x) - (M 300000 - P 300000) ≤ 0.006 := by
  have h300 : ⌊(300000 : ℝ)⌋₊ = 300000 := by norm_num
  have hN := Nat.floor_mono hx
  rw [h300] at hN
  rw [pp_gap x, pp_gap 300000, h300, ← sum_Ioc_consecutive _ (Nat.zero_le 300000) hN,
    add_sub_cancel_left, ← sum_filter]
  refine ⟨sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity)),
    pp_tail_bound _ hN _ ?_⟩
  intro n hn
  obtain ⟨hi,hp⟩ := mem_filter.mp hn
  exact ⟨mem_Ioc.mp hi,hp⟩

end Mert

namespace Mert
open Finset Real

private theorem log_slope {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v-u)/v ≤ log v - log u ∧ log v - log u ≤ (v-u)/u := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at h
    rw [sub_div, div_self hv.ne']
    linarith only [h]
  · have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h
    rw [sub_div, div_self hu.ne']
    exact h

private theorem log_step {n : ℝ} (hn : 2999 ≤ n) :
    0 < log n ∧ log n ≤ log (n+1) ∧ log (n+1) - log n ≤ 0.00034 := by
  have hn' : 0 < n := by linarith
  refine ⟨log_pos (by linarith), log_le_log hn' (by linarith), ?_⟩
  apply (log_slope hn' (show 0 < n+1 by linarith)).2.trans
  rw [div_le_iff₀ hn']
  linarith

private theorem range_step {u v p c : ℝ} (q : ℝ)
    (hu : 0 < u) (huv : u ≤ v) (hd : v-u ≤ 0.00034)
    (hp : -0.030 ≤ p-u+c ∧ p-u+c ≤ 0.040) :
    log v + (q-v+c+0.03034)/v ≤ log u + (p-u+c+0.03034)/u + (q-p)/v ∧
    log u + (p-u+c-0.040)/u + (q-p)/v ≤ log v + (q-v+c-0.040)/v := by
  obtain ⟨h₁,h₂⟩ := log_slope hu (hu.trans_le huv)
  constructor
  · have h := div_le_div_of_nonneg_left
      (show 0 ≤ p-u+c+0.03034-(v-u) by linarith [hp.1]) hu huv
    simp only [div_eq_mul_inv] at h₂ h ⊢
    linarith only [h₂,h]
  · have h := div_le_div_of_nonneg_left
      (show 0 ≤ -(p-u+c-0.040) by linarith [hp.2]) hu huv
    simp only [div_eq_mul_inv] at h₁ h ⊢
    linarith only [h₁,h]

private theorem P_increment (n : ℕ) (hn : 2999 ≤ n) :
    (if (n+1).Prime then (1:ℝ)/(↑(n+1 : ℕ)) else 0) =
      (P (↑(n+1 : ℕ)) - P n) / log (↑(n+1 : ℕ)) := by
  have hl : 0 < log (↑(n+1 : ℕ)) := log_pos (by exact_mod_cast (show 1 < n+1 by omega))
  simp only [P, Nat.floor_natCast, Finset.sum_filter]
  rw [Finset.sum_Icc_succ_top (show 1 ≤ n+1 by omega), add_sub_cancel_left]
  by_cases h : (n+1).Prime
  · rw [if_pos h, if_pos h, div_right_comm, div_self hl.ne']
  · simp [h]

private theorem range_log (c : ℝ)
    (hp : ∀ t : ℝ, 2999 ≤ t → -0.030 ≤ P t - log t + c ∧ P t - log t + c ≤ 0.040)
    {y n : ℕ} (hy : 3000 ≤ y) (hn : y ≤ n) :
    log (log n) - log (log y) + (P n-log n+c+0.03034)/log n - 0.07034/log y ≤
        (∑ p ∈ (Icc y n).filter Nat.Prime, (1:ℝ)/p) ∧
    (∑ p ∈ (Icc y n).filter Nat.Prime, (1:ℝ)/p) ≤
        log (log n) - log (log y) + (P n-log n+c-0.040)/log n + 0.07034/log y := by
  rw [Finset.sum_filter]
  induction n, hn using Nat.le_induction with
  | base =>
    have hp' := hp (↑(y-1 : ℕ)) (by exact_mod_cast (show 2999 ≤ y-1 by omega))
    have step := log_step (n := ↑(y-1 : ℕ)) (by exact_mod_cast (show 2999 ≤ y-1 by omega))
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ y)] at step
    have d := P_increment (y-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y)] at d
    rw [Icc_self, sum_singleton, d, sub_self, zero_add, zero_add, ← sub_div, ← add_div]
    constructor <;> apply (div_le_div_iff_of_pos_right (step.1.trans_le step.2.1)).2 <;>
      linarith only [hp'.1,hp'.2,step.2.1,step.2.2]
  | succ n h ih =>
    have hn' : 2999 ≤ (n:ℝ) := by exact_mod_cast (show 2999 ≤ n by omega)
    have step := log_step hn'
    rw [← Nat.cast_add_one] at step
    have r := range_step (P (↑(n+1 : ℕ))) step.1 step.2.1 step.2.2 (hp n hn')
    rw [Finset.sum_Icc_succ_top (show y ≤ n+1 by omega), P_increment n (by omega)]
    constructor
    · linarith only [r.1,ih.1]
    · linarith only [r.2,ih.2]

private theorem factor_bounds {t : ℝ} (ht : 1 < t) (b : Prop) [Decidable b] :
    (if b then log (t/(t-1)) else 0) ≤
      (if b then 1/t else 0) + 1/(t-1) - 1/t ∧
    (if b then 1/t else 0) - 1/t + 1/(t+1) ≤
      (if b then log (1+1/t) else 0) := by
  have h : 0 < t := by linarith
  have h' : 0 < t-1 := by linarith
  by_cases hb : b
  · simp only [if_pos hb, add_sub_cancel_left, sub_self, zero_add]
    constructor
    · rw [Real.log_div h.ne' h'.ne']
      simpa using (log_slope h' h).2
    · rw [show 1+1/t = (t+1)/t by rw [add_div, div_self h.ne'],
        Real.log_div (by positivity) h.ne']
      simpa using (log_slope h (show 0 < t+1 by positivity)).1
  · simp only [if_neg hb]
    have hu := one_div_le_one_div_of_le h' (show t-1 ≤ t by linarith)
    have hl := one_div_le_one_div_of_le h (show t ≤ t+1 by linarith)
    constructor <;> linarith only [hu,hl]

private theorem factor_sums {y n : ℕ} (hy : 3000 ≤ y) (hn : y-1 ≤ n) :
    (∑ p ∈ (Icc y n).filter Nat.Prime, log ((p:ℝ)/(p-1:ℝ))) ≤
        (∑ p ∈ (Icc y n).filter Nat.Prime, (1:ℝ)/p) + 1/((y:ℝ)-1) - 1/(n:ℝ) ∧
    (∑ p ∈ (Icc y n).filter Nat.Prime, (1:ℝ)/p) - 1/(y:ℝ) + 1/((n:ℝ)+1) ≤
        (∑ p ∈ (Icc y n).filter Nat.Prime, log (1+1/(p:ℝ))) := by
  simp only [Finset.sum_filter]
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Finset.Icc_eq_empty_of_lt (by omega : y-1 < y), Nat.cast_pred (by omega : 0 < y)]
  | succ n h ih =>
    have step := factor_bounds (t := ↑(n+1 : ℕ))
      (by exact_mod_cast (show 1 < n+1 by omega)) (n+1).Prime
    simp only [Nat.cast_add_one, add_sub_cancel_right] at step
    simp only [Finset.sum_Icc_succ_top (show y ≤ n+1 by omega), Nat.cast_add_one, add_sub_cancel_right]
    constructor
    · linarith only [step.1, ih.1]
    · linarith only [step.2, ih.2]

private theorem log_window {t : ℝ} (ht : 3000 ≤ t) :
    7 ≤ log t ∧ log t ≤ 0.0029 * (t-1) := by
  have lo := Real.log_le_log (by norm_num : (0:ℝ) < 2^11)
    (show (2:ℝ)^11 ≤ t by linarith)
  have hi := Real.log_le_log (by norm_num : (0:ℝ) < 3000)
    (by norm_num : (3000:ℝ) ≤ 2^12)
  rw [Real.log_pow] at lo hi
  norm_num at lo hi
  have hs := (log_slope (by norm_num : (0:ℝ) < 3000) (show 0 < t by linarith)).2
  constructor
  · linarith only [lo,Real.log_two_gt_d9]
  · linarith only [hi,hs,Real.log_two_lt_d9,ht]

private theorem upper_log_window {y z : ℝ} (hy : 3000 ≤ y) (hz : y ≤ z)
    (hb : z ≤ 0.85 * y^2) :
    log (log z) - log (log y) + 0.07034 / log y + 1 / (y-1) ≤ log 2 := by
  have y0 : 0 < y := by linarith
  have z0 := y0.trans_le hz
  obtain ⟨hl,hu⟩ := log_window hy
  have hL : 0 < log y := by linarith
  have hZ := hL.trans_le (Real.log_le_log y0 hz)
  have h := Real.log_le_log z0 hb
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  norm_num at h
  have h' : log z - 2*log y ≤ -0.15 := by
    linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.85)]
  have he := (log_slope (by positivity : 0 < 2*log y) hZ).2
  rw [Real.log_mul (by norm_num) hL.ne'] at he
  have hD : (log z-2*log y)/(2*log y) ≤ -0.075/log y := by
    rw [div_le_div_iff₀ (by positivity) hL]
    nlinarith only [mul_le_mul_of_nonneg_right h' hL.le]
  have hR : 1/(y-1) ≤ 0.0029/log y := by
    rw [div_le_div_iff₀ (by linarith) hL]
    linarith only [hu]
  simp only [div_eq_mul_inv] at he hD hR ⊢
  linarith only [he,hD,hR,inv_pos.mpr hL]

private theorem lower_log_window {y z : ℝ} (hy : 3000 ≤ y)
    (hb : 1.16 * y^2 ≤ z) :
    log 2 < log (log z) - log (log y) - 0.07034 / log y - 1/y := by
  have y0 : 0 < y := by linarith
  obtain ⟨hl,hu⟩ := log_window hy
  have hL : 0 < log y := by linarith
  have h := Real.log_le_log (by positivity : 0 < 1.16 * y^2) hb
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  norm_num at h
  have hc : (0.148:ℝ) ≤ log 1.16 := by
    have := Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 0.16)
    rw [show (1:ℝ)+0.16 = 1.16 by norm_num] at this
    linarith only [this]
  have h' : (2*log y) * (1 + 0.074 / log y) ≤ log z := by
    rw [mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hL.ne']
    linarith only [h,hc]
  have he := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hL.ne'] at he
  have hD : 0.0735 / log y ≤ log (1 + 0.074/log y) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity))
    field_simp
    linarith only [hl]
  have hR : 1/y ≤ 0.0029/log y := by
    rw [div_le_div_iff₀ y0 hL]
    linarith only [hu]
  simp only [div_eq_mul_inv] at he hD hR ⊢
  linarith only [he,hD,hR,inv_pos.mpr hL]

private theorem upper_product (c : ℝ)
    (hp : ∀ t : ℝ, 2999 ≤ t → -0.030 ≤ P t - log t + c ∧ P t - log t + c ≤ 0.040)
    {y n : ℕ} (hy : 3000 ≤ y) (hn : y ≤ n) (hb : (n:ℝ) ≤ 0.85 * (y:ℝ)^2) :
    (∏ p ∈ (Icc y n).filter Nat.Prime, (p:ℚ)/((p:ℚ)-1)) ≤ 2 := by
  have hy' : 3000 ≤ (y:ℝ) := by exact_mod_cast hy
  have hn' : 2999 ≤ (n:ℝ) := by exact_mod_cast (show 2999 ≤ n by omega)
  have he := (range_log c hp hy hn).2
  have hf := (factor_sums (n := n) hy (by omega)).1
  have hw := upper_log_window hy' (by exact_mod_cast hn) hb
  have hL : 0 < log n := (log_step hn').1
  have ha : (P n-log n+c-0.040)/log n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [(hp n hn').2]) hL.le
  have h0 : ∀ p ∈ (Icc y n).filter Nat.Prime, 0 < (p:ℝ)/(p-1:ℝ) := by
    intro p h
    have h1 : 1 < (p:ℝ) := by exact_mod_cast (mem_filter.mp h).2.one_lt
    exact div_pos (by linarith) (by linarith)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  apply (Real.log_le_log_iff (Finset.prod_pos h0) (by norm_num)).mp
  rw [Real.log_prod (fun p h => (h0 p h).ne')]
  linarith only [he,hf,hw,ha,show 0 ≤ 1/(n:ℝ) by positivity]

private theorem lower_product (c : ℝ)
    (hp : ∀ t : ℝ, 2999 ≤ t → -0.030 ≤ P t - log t + c ∧ P t - log t + c ≤ 0.040)
    {y n : ℕ} (hy : 3000 ≤ y) (hn : y ≤ n) (hb : 1.16 * (y:ℝ)^2 ≤ (n:ℝ)) :
    2 < (∏ p ∈ (Icc y n).filter Nat.Prime, (1+1/(p:ℚ))) := by
  have hy' : 3000 ≤ (y:ℝ) := by exact_mod_cast hy
  have hn' : 2999 ≤ (n:ℝ) := by exact_mod_cast (show 2999 ≤ n by omega)
  have he := (range_log c hp hy hn).1
  have hf := (factor_sums (n := n) hy (by omega)).2
  have hw := lower_log_window hy' hb
  have hL : 0 < log n := (log_step hn').1
  have ha : 0 ≤ (P n-log n+c+0.03034)/log n :=
    div_nonneg (by linarith only [(hp n hn').1]) hL.le
  have h0 : ∀ p ∈ (Icc y n).filter Nat.Prime, 0 < 1+1/(p:ℝ) := by
    intro p _
    positivity
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  apply (Real.log_lt_log_iff (by norm_num) (Finset.prod_pos h0)).mp
  rw [Real.log_prod (fun p h => (h0 p h).ne')]
  linarith only [he,hf,hw,ha,show 0 ≤ 1/((n:ℝ)+1) by positivity]

theorem products (c : ℝ)
    (hp : ∀ t : ℝ, 2999 ≤ t → -0.030 ≤ P t - Real.log t + c ∧ P t - Real.log t + c ≤ 0.040) :
    ∀ y : ℕ, 3000 ≤ y →
    let x0 := 85 * (y*y) / 100
    let x1 := (116 * (y*y) + 99) / 100
    (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 ∧
      2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime, (1 + 1 / (p : ℚ))) := by
  intro y hy x0 x1
  have hlarge : 3000*y ≤ y*y := Nat.mul_le_mul_right y hy
  have lo : y ≤ x0 := by dsimp [x0]; omega
  have hi : y ≤ x1 := by dsimp [x1]; omega
  constructor
  · apply upper_product c hp hy lo
    have h : 100*(x0:ℝ) ≤ 85*((y:ℝ)*y) := by
      exact_mod_cast (show 100*x0 ≤ 85*(y*y) by dsimp [x0]; omega)
    nlinarith only [h]
  · apply lower_product c hp hy hi
    have h : 116*((y:ℝ)*y) ≤ 100*(x1:ℝ) := by
      exact_mod_cast (show 116*(y*y) ≤ 100*x1 by dsimp [x1]; omega)
    nlinarith only [h]

end Mert

namespace Mert
open Real

theorem shift_to_primes
    (hm : ∀ x : ℝ, 300000 ≤ x →
      -0.024 ≤ M x - log x + 0.57722 ∧ M x - log x + 0.57722 ≤ 0.040)
    (hw : ∀ n : ℕ, 2999 ≤ n → n ≤ 300000 →
      -(3:ℝ)/1000 ≤ P n - Real.log ((n:ℝ)+1) + 133/100 ∧
        P n - Real.log (n:ℝ) + 133/100 ≤ 24/1000)
    (hoff : (750:ℝ)/1000 ≤ M 300000 - P 300000 ∧ M 300000 - P 300000 ≤ 756/1000)
    (t : ℝ) (ht : 2999 ≤ t) :
    -0.030 ≤ P t - log t + (0.57722 + (M 300000 - P 300000)) ∧
      P t - log t + (0.57722 + (M 300000 - P 300000)) ≤ 0.040 := by
  rcases le_or_gt 300000 t with hl | hl
  · obtain ⟨hl1,hl2⟩ := hm t hl
    obtain ⟨hg1,hg2⟩ := M_P_gap t hl
    constructor <;> linarith only [hl1,hl2,hg1,hg2]
  · have hp : (0:ℝ) < t := by linarith
    have le : 2999 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; exact ht)
    have hpos : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
    have low := Nat.floor_le hp.le
    have up := Nat.lt_floor_add_one t
    have hf : ⌊t⌋₊ ≤ 300000 := by exact_mod_cast low.trans hl.le
    obtain ⟨h1,h2⟩ := hw _ le hf
    have eq : P (⌊t⌋₊:ℝ) = P t := by simp [P]
    rw [eq] at h1 h2
    constructor
    · linarith only [h1, log_le_log hp up.le, hoff.1]
    · linarith only [h2, log_le_log hpos low, hoff.2]

end Mert

/-! ## Integer logarithm bounds -/

namespace MWindow

def scale : ℕ := 10000000000

def powSeries (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => powSeries u v i + 720720 / (i+1) * u^(i+1) * v^(15-i)

def nLog (n : ℕ) : ℕ :=
  let k := n.log2 + 1
  let v := 2^k
  k * 6931471803 - ((scale * powSeries (v-n) v 16) / (720720 * v^16) + 152589)

def nHigh (n : ℕ) : ℕ := nLog n + 305300

end MWindow

/-! The packed prime sieve is adapted from @LordMike's A350399 proof via
the proof of A047802.R1.H2.R1.H1. We need the primality of each unmarked
integer from 2 through 300000. -/

namespace A047802Blocks

/-! The prime sieve on one big `Nat` is the project kernel toolkit (`KT_Tools`, @LordMike). -/

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

def sieveOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m => allBelow (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)

theorem sieve_spec (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (i : ℕ) (h2 : 2 ≤ i)
    (hi : i < N) : (cm N L).testBit i = false ↔ i.Prime := by
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allBelow_spec,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hB, hL⟩, hA⟩ := h
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have sound : ∀ k, (cm N L).testBit k = true → ¬ k.Prime := by
    intro k hk hpr
    obtain ⟨p, hp, h1, h3, -⟩ := (cm_testBit N L hpos k).1 hk
    have := (hL p hp).1
    rcases (Nat.dvd_prime hpr).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra hnp
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hqd := Nat.minFac_dvd i
    have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
    generalize i.minFac = q at hq hqd hsq
    have hqB : q < B + 1 := by
      by_contra hc
      have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hqL : q ∈ L := by
      rcases hA q hqB with (h | h) | h
      · have := hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have hne : q ≠ i := fun e => hnp (e ▸ hq)
    obtain ⟨m, hm⟩ := hqd
    have hm2 : 2 * q ≤ i := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN := (hL q hqL).2
    have : (cm N L).testBit i = true :=
      (cm_testBit N L hpos i).2 ⟨q, hqL, hm2, ⟨m, hm⟩, by omega⟩
    rw [hf] at this
    cases this
  · intro hpr
    by_contra hc
    exact sound i (by simpa using hc) hpr
end A047802Blocks

namespace MWindow

def hiScale : ℕ := 100000000000000000000

def hiSeries (u v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => hiSeries u v i + 5624043567677125526551547131200 / (i+1) * u^(i+1) * v^(71-i)

def logLo (n : ℕ) : ℕ :=
  let k := n.log2 + 1
  let v := 2^k
  k * 69314718055994530940 -
    (hiScale * hiSeries (v-n) v 72 / (5624043567677125526551547131200 * v^72) + 2)

def logHi (n : ℕ) : ℕ := logLo n + 50

end MWindow

namespace MWindow

/-- Clear all the denominators of the first t Taylor terms with one common multiplier. -/
theorem series_cast (l t u v : ℕ) (s : ℕ → ℕ) (hl : 0 < l) (hv : 0 < v)
    (hd : ∀ i < t, i + 1 ∣ l)
    (hs : s 0 = 0)
    (hr : ∀ i, s (i+1) = s i + l / (i+1) * u^(i+1) * v^(t-1-i)) :
    (s t : ℝ) / ((l * v^t : ℕ) : ℝ) =
      ∑ i ∈ Finset.range t, ((u : ℝ) / v) ^ (i + 1) / (i + 1) := by
  have step (i : ℕ) (hi : i < t) :
      ((l / (i+1) * u^(i+1) * v^(t-1-i) : ℕ) : ℝ) / ((l * v^t : ℕ) : ℝ) =
        ((u : ℝ) / v) ^ (i+1) / (i+1) := by
    have hc : ((l / (i+1) : ℕ) : ℝ) = (l : ℝ) / (i+1) := by
      apply (eq_div_iff (by positivity : (i : ℝ) + 1 ≠ 0)).2
      exact_mod_cast Nat.div_mul_cancel (hd i hi)
    push_cast
    rw [hc, div_pow]
    have he : (v : ℝ) ^ t = (v : ℝ) ^ (t-1-i) * (v : ℝ) ^ (i+1) := by
      rw [← pow_add, show t-1-i+(i+1) = t by omega]
    rw [he]
    field_simp
  suffices ∀ j ≤ t, (s j : ℝ) / ((l * v^t : ℕ) : ℝ) =
      ∑ i ∈ Finset.range j, ((u : ℝ) / v) ^ (i + 1) / (i + 1) from this t le_rfl
  intro j hj
  induction j with
  | zero => simp [hs]
  | succ j ih =>
    rw [hr, Nat.cast_add, add_div, ih (by omega), step j hj, Finset.sum_range_succ]

private theorem nat_floor_interval (a d : ℕ) (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d ∧
      (a : ℝ) / d ≤ ((a / d : ℕ) : ℝ) + 1 := by
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < (d : ℝ))).2
    exact_mod_cast Nat.div_mul_le_self a d
  · apply (div_le_iff₀ (by positivity : 0 < (d : ℝ))).2
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hd).le

private theorem series_log_error (n k t v : ℕ) (hn : 0 < n)
    (hk : v = 2^k) (hv : n ≤ v) (hv' : v ≤ 2*n) :
    |(∑ i ∈ Finset.range t, (((v-n : ℕ) : ℝ) / v)^(i+1) / (i+1)) +
      (Real.log (n : ℝ) - (k : ℝ) * Real.log 2)| ≤ (1/2 : ℝ)^t := by
  let z := ((v-n : ℕ) : ℝ) / v
  have vp : 0 < v := hn.trans_le hv
  have h0 : 0 ≤ z := by unfold z; positivity
  have h1 : z ≤ 1/2 := by
    unfold z
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < v), Nat.cast_sub hv]
    have hc : (v : ℝ) ≤ 2*n := by exact_mod_cast hv'
    linarith
  have he : |z| < 1 := by rw [abs_of_nonneg h0]; linarith
  have hnz : 1 - z = (n : ℝ) / v := by
    unfold z
    rw [Nat.cast_sub hv]
    field_simp
    ring
  have hvlog : Real.log (v : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [hk, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hb := Real.abs_log_sub_add_sum_range_le he t
  rw [hnz, Real.log_div (by positivity) (by positivity), hvlog, abs_of_nonneg h0] at hb
  refine hb.trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 1-z)).2
  calc
    z ^ (t+1) ≤ (1/2 : ℝ) ^ (t+1) := pow_le_pow_left₀ h0 h1 _
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem series_round (n k t v l S err : ℕ) (s : ℕ → ℕ)
    (hn : 0 < n) (hk : v = 2^k) (hv : n ≤ v) (hv' : v ≤ 2*n)
    (hl : 0 < l) (hd : ∀ i < t, i + 1 ∣ l)
    (hs : s 0 = 0)
    (hr : ∀ i, s (i+1) = s i + l / (i+1) * (v-n)^(i+1) * v^(t-1-i))
    (he : (S : ℝ) * (1/2 : ℝ)^t ≤ err) :
    let q := S * s t / (l * v^t)
    (q : ℝ) - err ≤ (S : ℝ) * ((k : ℝ) * Real.log 2 - Real.log (n : ℝ)) ∧
    (S : ℝ) * ((k : ℝ) * Real.log 2 - Real.log (n : ℝ)) ≤ (q : ℝ) + (err : ℝ) + 1 := by
  dsimp only
  have vp := hn.trans_le hv
  have ha := series_log_error n k t v hn hk hv hv'
  rw [← series_cast l t (v-n) v s hl vp hd hs hr] at ha
  have hb := (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg S)).trans he
  rw [← abs_of_nonneg (Nat.cast_nonneg S : (0 : ℝ) ≤ S), ← abs_mul] at hb
  obtain ⟨hlb, hub⟩ := abs_le.mp hb
  obtain ⟨hlo, hhi⟩ := nat_floor_interval (S * s t) (l * v^t) (by positivity)
  rw [Nat.cast_mul, mul_div_assoc] at hlo hhi
  constructor
  · linarith only [hlo, hub]
  · linarith only [hhi, hlb]

theorem rounded_log_interval (n k S l u q err width : ℕ)
    (hn : 1 ≤ n)
    (hl : (l : ℝ) ≤ (S : ℝ) * Real.log 2)
    (hu : (S : ℝ) * Real.log 2 ≤ u)
    (hw : k * u + 2 * err + 1 ≤ k * l + width)
    (hq : (q : ℝ) - err ≤ (S : ℝ) * ((k : ℝ) * Real.log 2 - Real.log (n : ℝ)) ∧
      (S : ℝ) * ((k : ℝ) * Real.log 2 - Real.log (n : ℝ)) ≤ (q : ℝ) + (err : ℝ) + 1) :
    let a := k * l - (q + (err + 1))
    (a : ℝ) ≤ (S : ℝ) * Real.log (n : ℝ) ∧
      (S : ℝ) * Real.log (n : ℝ) ≤ ((a + width : ℕ) : ℝ) := by
  dsimp only
  have hkl := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)
  have hku := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)
  have hwidth : (k : ℝ) * u + 2 * err + 1 ≤ (k : ℝ) * l + width := by exact_mod_cast hw
  constructor
  · by_cases h : q + (err + 1) ≤ k * l
    · rw [Nat.cast_sub h]
      push_cast
      linarith only [hq.2, hkl]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  · have hh : (k : ℝ) * l ≤ ((k * l - (q + (err + 1)) : ℕ) : ℝ) + (q + ((err : ℝ) + 1)) := by
      exact_mod_cast (show k * l ≤ k * l - (q + (err+1)) + (q + (err+1)) by omega)
    rw [Nat.cast_add]
    linarith only [hwidth, hku, hq.1, hh]

theorem nLog_bounds (n : ℕ) (h : 2 ≤ n) (hu : n ≤ 300001) :
    (nLog n : ℝ) ≤ (scale : ℝ) * Real.log (n:ℝ) ∧
      (scale : ℝ) * Real.log (n:ℝ) ≤ (nHigh n : ℝ) := by
  let k := n.log2 + 1
  let v : ℕ := 2^k
  have hn : n ≠ 0 := by omega
  have hv : n ≤ v := Nat.lt_log2_self.le
  have hv' : v ≤ 2 * n := by
    unfold v k
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hn)
  have hk : k ≤ 19 := (Nat.log2_lt hn).mpr (show n < 2^19 by omega)
  have hl : (6931471803 : ℕ) ≤ (scale : ℝ) * Real.log 2 := by
    norm_num [scale]
    linarith only [Real.log_two_gt_d9]
  have hup : (scale : ℝ) * Real.log 2 ≤ (6931471808 : ℕ) := by
    norm_num [scale]
    linarith only [Real.log_two_lt_d9]
  have hd : ∀ i < 16, i + 1 ∣ 720720 := by decide
  have he : (scale : ℝ) * (1/2 : ℝ)^16 ≤ (152588 : ℕ) := by norm_num [scale]
  have hq := series_round n k 16 v 720720 scale 152588 (powSeries (v-n) v)
    (by omega) rfl hv hv' (by decide) hd rfl (fun i => powSeries.eq_2 _ _ i) he
  exact rounded_log_interval n k scale 6931471803 6931471808 _ 152588 305300
    (by omega) hl hup (by omega) hq

end MWindow

namespace MWindow

private theorem high_round (n k v : ℕ) (hn : 0 < n) (hk : v = 2^k)
    (hv : n ≤ v) (hv' : v ≤ 2*n) :
    let q : ℕ := hiScale * hiSeries (v-n) v 72 / (5624043567677125526551547131200 * v^72)
    (q : ℝ) - (1:ℕ) ≤ (hiScale : ℝ) * ((k : ℝ) * Real.log 2 - Real.log (n : ℝ)) ∧
    (hiScale : ℝ) * ((k : ℝ) * Real.log 2 - Real.log (n : ℝ)) ≤ (q : ℝ) + (1:ℕ) + 1 := by
  have hd : ∀ i < 72, i + 1 ∣ 5624043567677125526551547131200 := by decide
  exact series_round n k 72 v 5624043567677125526551547131200 hiScale 1 (hiSeries (v-n) v)
    hn hk hv hv' (by decide) hd rfl (fun i => hiSeries.eq_2 _ _ i) (by norm_num [hiScale])

private theorem high_two :
    (69314718055994530940 : ℕ) ≤ (hiScale : ℝ) * Real.log 2 ∧
    (hiScale : ℝ) * Real.log 2 ≤ (69314718055994530943 : ℕ) := by
  have hq : hiScale * hiSeries (2-1) 2 72 / (5624043567677125526551547131200 * 2^72) =
      69314718055994530941 := by decide +kernel
  have h0 := high_round 1 1 2 (by decide) rfl (by decide) (by decide)
  dsimp only at h0
  rw [hq] at h0
  norm_num at h0 ⊢
  exact h0

theorem log_bounds (n : ℕ) (h : 1 ≤ n) (hu : n ≤ 600) :
    (logLo n : ℝ) ≤ (hiScale : ℝ) * Real.log (n:ℝ) ∧
      (hiScale : ℝ) * Real.log (n:ℝ) ≤ (logHi n : ℝ) := by
  let k := n.log2 + 1
  let v : ℕ := 2^k
  have hn : n ≠ 0 := by omega
  have hv : n ≤ v := Nat.lt_log2_self.le
  have hv' : v ≤ 2 * n := by
    unfold v k
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hn)
  have hk : k ≤ 10 := (Nat.log2_lt hn).mpr (show n < 2^10 by omega)
  exact rounded_log_interval n k hiScale 69314718055994530940 69314718055994530943 _ 1 50
    h high_two.1 high_two.2 (by omega) (high_round n k v h rfl hv hv')

end MWindow

namespace Mert
open MWindow

def cLow (c : Coeff) : ℤ := (c.m:ℤ) * logLo c.d - (c.p:ℤ) * logHi c.d
def cHigh (c : Coeff) : ℤ := (c.m:ℤ) * logHi c.d - (c.p:ℤ) * logLo c.d
def qLow (c : Coeff) : ℤ := (c.p:ℤ) * (logLo c.d:ℤ)^2 - (c.m:ℤ) * (logHi c.d:ℤ)^2
def qHigh (c : Coeff) : ℤ := (c.p:ℤ) * (logHi c.d:ℤ)^2 - (c.m:ℤ) * (logLo c.d:ℤ)^2
def eHigh (c : Coeff) : ℤ :=
  (c.d:ℤ) * ((c.p:ℤ) + c.m) * ((logHi 500:ℤ) + logHi 600 - logLo c.d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coefficient_values :
    (AA.map cLow).sum = 999999999999437803205378429514886 ∧
    (AA.map cHigh).sum = 999999999999437805363171514264786 ∧
    (AA.map qLow).sum = -115909387767659936306543509219632336350747308585104942 ∧
    (AA.map qHigh).sum = -115909387767659935388865422180950724679498827211544942 ∧
    (AA.map eHigh).sum = 1302367170457511101283778140903773405 := by
  decide +kernel

end Mert

namespace Mert
open MWindow

private theorem abs_log_growth (c : Coeff) (hl : 1 ≤ c.d) (hu : c.d ≤ 600) :
    (10^33 : ℝ) * ((c.d:ℝ) * |c.b| * (Real.log 300000 - Real.log c.d)) ≤ (eHigh c : ℝ) := by
  have hd : (1:ℝ) ≤ c.d := by exact_mod_cast hl
  have hd' : (c.d:ℝ) ≤ 600 := by exact_mod_cast hu
  have h0 := Real.log_le_log (x := (c.d:ℝ)) (y := 300000) (by linarith) (by linarith)
  have he : Real.log 300000 = Real.log 500 + Real.log 600 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have ha := (log_bounds 500 (by decide) (by decide)).2
  have hb := (log_bounds 600 (by decide) (by decide)).2
  have hc := (log_bounds c.d hl hu).1
  norm_num only [Nat.cast_ofNat] at ha hb
  have h1 : (hiScale : ℝ) * (Real.log 300000 - Real.log c.d) ≤
      (logHi 500 : ℝ) + logHi 600 - logLo c.d := by
    rw [he, mul_sub, mul_add]
    exact sub_le_sub (add_le_add ha hb) hc
  have h2 : |(c.p:ℝ) - c.m| ≤ (c.p:ℝ) + c.m := by
    rw [abs_le]
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) c.p, Nat.cast_nonneg (α := ℝ) c.m]
  have h3 := mul_le_mul h2 h1 (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h0)) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg c.d)
  unfold eHigh Coeff.b
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10000000000000)]
  push_cast
  generalize (logHi 500 : ℝ) = aa, (logHi 600 : ℝ) = bb at h4 ⊢
  simp only [hiScale, Nat.cast_ofNat] at h4
  linarith only [h4]

private theorem weighted_signs (p m : ℕ) {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    (p:ℝ) * l - (m:ℝ) * u ≤ ((p:ℝ) - m) * x ∧
    ((p:ℝ) - m) * x ≤ (p:ℝ) * u - (m:ℝ) * l := by
  rw [sub_mul]
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)),
    sub_le_sub (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))⟩

private theorem point_bounds (c : Coeff) (hl : 1 ≤ c.d) (hu : c.d ≤ 600) :
    (cLow c : ℝ) ≤ -(10^33 : ℝ) * (c.b * Real.log (c.d:ℝ)) ∧
    -(10^33 : ℝ) * (c.b * Real.log (c.d:ℝ)) ≤ (cHigh c : ℝ) ∧
    (qLow c : ℝ) ≤ (2*10^53 : ℝ) * (c.b * Real.log (c.d:ℝ)^2 / 2) ∧
    (2*10^53 : ℝ) * (c.b * Real.log (c.d:ℝ)^2 / 2) ≤ (qHigh c : ℝ) ∧
    (10^33 : ℝ) * ((c.d:ℝ) * |c.b| * (Real.log 300000 - Real.log c.d)) ≤ (eHigh c : ℝ) := by
  obtain ⟨ha, hb⟩ := log_bounds c.d hl hu
  have hc := weighted_signs c.m c.p ha hb
  have hq := weighted_signs c.p c.m (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2)
    (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans ha) hb 2)
  refine ⟨?_, ?_, ?_, ?_, abs_log_growth c hl hu⟩
  all_goals
    unfold Coeff.b
    simp only [cLow, cHigh, qLow, qHigh, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
    norm_num [hiScale] at hc hq
  · linarith only [hc.1]
  · linarith only [hc.2]
  · linarith only [hq.1]
  · linarith only [hq.2]

private theorem scaled_le (a : List Coeff) (f : Coeff → ℤ) (g : Coeff → ℝ) (s : ℝ)
    (h : ∀ c ∈ a, (f c:ℝ) ≤ s * g c) :
    ((a.map f).sum : ℝ) ≤ s * (a.map g).sum := by
  induction a with
  | nil => simp
  | cons c a ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.cast_add, mul_add]
    exact add_le_add (h c (List.mem_cons_self ..)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem scaled_ge (a : List Coeff) (f : Coeff → ℤ) (g : Coeff → ℝ) (s : ℝ)
    (h : ∀ c ∈ a, s * g c ≤ (f c:ℝ)) :
    s * (a.map g).sum ≤ ((a.map f).sum : ℝ) := by
  induction a with
  | nil => simp
  | cons c a ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.cast_add, mul_add]
    exact add_le_add (h c (List.mem_cons_self ..)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem list_bounds (a : List Coeff) (ha : ∀ c ∈ a, 1 ≤ c.d ∧ c.d ≤ 600) :
    ((a.map cLow).sum : ℝ) ≤ -(10^33 : ℝ) * (a.map fun c => c.b * Real.log (c.d:ℝ)).sum ∧
    -(10^33 : ℝ) * (a.map fun c => c.b * Real.log (c.d:ℝ)).sum ≤ ((a.map cHigh).sum : ℝ) ∧
    ((a.map qLow).sum : ℝ) ≤
      (2*10^53 : ℝ) * (a.map fun c => c.b * Real.log (c.d:ℝ)^2 / 2).sum ∧
    (2*10^53 : ℝ) * (a.map fun c => c.b * Real.log (c.d:ℝ)^2 / 2).sum ≤
      ((a.map qHigh).sum : ℝ) ∧
    (10^33 : ℝ) * (a.map fun c => ((c.d:ℝ) * |c.b|) * (Real.log 300000 - Real.log c.d)).sum ≤
      ((a.map eHigh).sum : ℝ) := by
  have hp := fun c h => point_bounds c (ha c h).1 (ha c h).2
  exact ⟨scaled_le _ _ _ _ (fun c h => (hp c h).1), scaled_ge _ _ _ _ (fun c h => (hp c h).2.1),
    scaled_le _ _ _ _ (fun c h => (hp c h).2.2.1), scaled_ge _ _ _ _ (fun c h => (hp c h).2.2.2.1),
    scaled_ge _ _ _ _ (fun c h => (hp c h).2.2.2.2)⟩

set_option maxRecDepth 8192 in
private theorem d_bounds : ∀ c ∈ AA, 1 ≤ c.d ∧ c.d ≤ 600 := by
  have h : AA.all (fun c => decide (1 ≤ c.d ∧ c.d ≤ 600)) = true := by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)

private theorem extract_constants (x y z : ℝ)
    (h : (999999999999437803205378429514886 : ℤ) ≤ -(10^33 : ℝ) * x ∧
      -(10^33 : ℝ) * x ≤ (999999999999437805363171514264786 : ℤ) ∧
      (-115909387767659936306543509219632336350747308585104942 : ℤ) ≤ (2*10^53 : ℝ) * y ∧
      (2*10^53 : ℝ) * y ≤ (-115909387767659935388865422180950724679498827211544942 : ℤ) ∧
      (10^33 : ℝ) * z ≤ (1302367170457511101283778140903773405 : ℤ)) :
    (0.999999999 ≤ -x ∧ -x ≤ 1.000000001) ∧
    (-0.00233 ≤ y + -x * 0.57722 ∧ y + -x * 0.57722 ≤ -0.00232) ∧
    1.002 / 300000 * z ≤ 0.00436 := by
  norm_num at h
  obtain ⟨hl,hu,hg,hh,he⟩ := h
  exact ⟨⟨by linarith only [hl], by linarith only [hu]⟩,
    ⟨by linarith only [hl,hg], by linarith only [hu,hh]⟩, by linarith only [he]⟩

private theorem use_bounds (a : List Coeff) (ha : ∀ c ∈ a, 1 ≤ c.d ∧ c.d ≤ 600)
    (hv : (a.map cLow).sum = 999999999999437803205378429514886 ∧
    (a.map cHigh).sum = 999999999999437805363171514264786 ∧
    (a.map qLow).sum = -115909387767659936306543509219632336350747308585104942 ∧
    (a.map qHigh).sum = -115909387767659935388865422180950724679498827211544942 ∧
    (a.map eHigh).sum = 1302367170457511101283778140903773405) :
    let x := -(a.map fun c => c.b * Real.log (c.d:ℝ)).sum
    let y := (a.map fun c => c.b * Real.log (c.d:ℝ)^2 / 2).sum
    let z := (a.map fun c => ((c.d:ℝ) * |c.b|) * (Real.log 300000 - Real.log c.d)).sum
    (0.999999999 ≤ x ∧ x ≤ 1.000000001) ∧
    (-0.00233 ≤ y + x * 0.57722 ∧ y + x * 0.57722 ≤ -0.00232) ∧
    1.002 / 300000 * z ≤ 0.00436 := by
  obtain ⟨l,u,g,h,e⟩ := hv
  have ha' := list_bounds a ha
  rw [l,u,g,h,e] at ha'
  exact extract_constants _ _ _ ha'

theorem constants :
    (0.999999999 ≤ C ∧ C ≤ 1.000000001) ∧
    (-0.00233 ≤ Q + C * 0.57722 ∧ Q + C * 0.57722 ≤ -0.00232) ∧
    1.002 / 300000 * err 300000 ≤ 0.00436 :=
  use_bounds AA d_bounds coefficient_values

end Mert

/-! ## Finite interval of primes -/

namespace MWindow
open A047802Blocks

/-! Bound the cumulative sum of log p / p using integer intervals scaled
by 10^10. A single natural number stores the lower bound in its low
40 bits and the upper bound in the remaining bits. If the low field
overflows during addition both bounds only become weaker. -/

def sep : ℕ := 1099511627776

def cost (p : ℕ) :=
  withVal (nLog p) (fun u => u / p + sep * ((u + 305300 + p-1) / p))

def word (k : ℕ) := 1 <<< k

theorem word_eq (k : ℕ) : word k = 2^k := by simp [word,Nat.shiftLeft_eq]

/-- Accumulate a dyadic range from the composite mask by splitting it in half. -/
def portion : ℕ → ℕ → ℕ → ℕ
  | 0, lo, m => if m % 2 = 0 then cost lo else 0
  | k+1, lo, m =>
    let w := 2^k
    withVal (m % word w) fun a =>
    withVal (m >>> w) fun b =>
    portion k lo a + portion k (lo+w) b

def block (d k m : ℕ) :=
  withVal ((m >>> k) % word (2^d)) fun w => portion d k w
def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]

/-- Use monotonicity on (x,y]. The constants include the offset 1.33
and the respective error allowances 0.003 and 0.024. -/
def endpoint (x a y b : ℕ) : Bool :=
  decide (y < 2999) ||
  (decide (nHigh (y+1) ≤ a%sep + 13330000000) &&
    decide (b/sep + 13060000000 ≤ nLog (x+1)))

/-- The list holds the binary logarithms of consecutive interval lengths.
The final two comparisons check the total span and the carried bounds. -/
def chain (m t z : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], x, a => decide (x = t) && decide (a = z)
  | d :: ds, x, a =>
    withVal (x+2^d) fun y =>
    withVal (a + block d (x+1) m) fun b =>
    endpoint x a y b && chain m t z ds y b

def strip (x a y b : ℕ) (D : List ℕ) : Bool :=
  withVal (cm 300001 ps) fun m => chain m y b D x a

end MWindow

namespace MWindow
open Mert A047802Blocks Finset

def BoundsLog : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 300001 →
   (nLog n : ℝ) ≤ scale * Real.log (n:ℝ) ∧ scale * Real.log (n:ℝ) ≤ nHigh n

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

/-- The lower field is reduced modulo sep, and any carry increases the upper bound. -/
def Valid (c : ℕ) (x : ℝ) : Prop :=
  (↑(c%sep) : ℝ) ≤ scale * x ∧ scale * x ≤ (↑(c/sep) : ℝ)

theorem Valid.zero : Valid 0 0 := by simp [Valid]

theorem Valid.add {a b : ℕ} {u v : ℝ} (ha : Valid a u) (hb : Valid b v) :
    Valid (a+b) (u+v) := by
  have hl : (a+b)%sep ≤ a%sep + b%sep := by
    rw [Nat.add_mod]
    exact Nat.mod_le _ _
  have hu : a/sep + b/sep ≤ (a+b)/sep := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < sep),add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  unfold Valid
  rw [mul_add]
  exact ⟨le_trans (by exact_mod_cast hl : (↑((a+b)%sep):ℝ) ≤ ↑(a%sep) + ↑(b%sep))
      (add_le_add ha.1 hb.1),
    le_trans (add_le_add ha.2 hb.2) (by exact_mod_cast hu)⟩

theorem valid_term_aux (p d l u : ℕ) (hd : 0 < d)
    (h0 : (l:ℝ) ≤ scale * Real.log (p:ℝ)) (h1 : scale * Real.log (p:ℝ) ≤ (u:ℝ)) :
    Valid (l/d + sep * ((u+d-1)/d)) (Real.log (p:ℝ) / d) := by
  have hdiv : u ≤ ((u+d-1)/d) * d := by
    have := Nat.mod_add_div (u+d-1) d
    have := Nat.mod_lt (u+d-1) hd
    rw [mul_comm]
    omega
  unfold Valid
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < sep),← mul_div_assoc]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  refine ⟨(le_div_iff₀ hd').mpr ?_, (div_le_iff₀ hd').mpr ?_⟩
  · refine le_trans ?_ h0
    exact_mod_cast (Nat.mul_le_mul_right d (Nat.mod_le (l / d) sep)).trans (Nat.div_mul_le_self _ _)
  · refine h1.trans ?_
    exact_mod_cast hdiv.trans (Nat.mul_le_mul_right d (Nat.le_add_left _ _))

theorem valid_term (hl : BoundsLog) (p d : ℕ) (hp : 2 ≤ p) (hu : p ≤ 300001)
    (hd : 0 < d) :
    Valid (nLog p/d + sep * ((nHigh p+d-1)/d)) (Real.log (p:ℝ) / d) := by
  obtain ⟨h0,h1⟩ := hl p hp hu
  exact valid_term_aux p d (nLog p) (nHigh p) hd h0 h1

theorem cost_valid (hl : BoundsLog) (p : ℕ) (hp : 2 ≤ p) (hu : p ≤ 300001) :
    Valid (cost p) (Real.log (p:ℝ) / p) := by
  rw [cost, withVal_eq]
  exact valid_term hl p p hp hu (by omega)

theorem P_nat (x : ℕ) :
    P x = ∑ n ∈ Icc 1 x, if n.Prime then Real.log (n:ℝ) / n else 0 := by
  simp [P,Finset.sum_filter]

theorem P_inc (x : ℕ) :
    P ((x+1:ℕ):ℝ) - P x = if (x+1).Prime then Real.log ((x+1:ℕ):ℝ) / (x+1:ℕ) else 0 := by
  have he : Icc 1 (x+1) = insert (x+1) (Icc 1 x) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  rw [P_nat,P_nat,he,sum_insert (by simp),add_sub_cancel_right]

theorem P_mono {x y : ℕ} (h : x ≤ y) : P x ≤ P y := by
  rw [P_nat,P_nat]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans h⟩
  · intro j _ _
    split
    · exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    · exact le_rfl

end MWindow

namespace MWindow
open Mert A047802Blocks

theorem portion_valid (hl : BoundsLog) (d x m : ℕ)
    (hx : 1 ≤ x) (hu : x + 2^d ≤ 300000)
    (hm : ∀ i < 2^d, m.testBit i = false ↔ Nat.Prime (x+i+1)) :
    Valid (portion d (x+1) m) (P ((x+2^d:ℕ):ℝ) - P x) := by
  induction d generalizing x m with
  | zero =>
    simp only [pow_zero,portion] at *
    rw [P_inc]
    have hb := hm 0 (by decide)
    simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_false_iff_not,
      add_zero] at hb
    have hh : m%2 = 0 ↔ (x+1).Prime := by
      have := Nat.mod_lt m (by decide : 0 < 2)
      rw [← hb]
      omega
    simp only [hh]
    by_cases h : (x+1).Prime
    · rw [if_pos h,if_pos h]
      exact cost_valid hl _ (by omega) (by omega)
    rw [if_neg h,if_neg h]
    exact Valid.zero
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ,mul_two] at hu hm ⊢
    have left := ih x (m % 2^(2^k)) hx (by omega) (by
      intro i hi
      rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
      exact hm _ (by omega))
    have right := ih (x+2^k) (m >>> 2^k) (by omega) (by omega) (by
      intro i hi
      rw [Nat.testBit_shiftRight,add_assoc x]
      exact hm _ (by omega))
    simp only [portion,withVal_eq,word_eq]
    rw [add_right_comm x 1 (2^k), ← add_assoc]
    have sum := left.add right
    rw [show ∀ a b c : ℝ, a-b+(c-a) = c-b by intros; ring] at sum
    exact sum

theorem block_valid (hl : BoundsLog) (d x m : ℕ)
    (hx : 1 ≤ x) (hu : x + 2^d ≤ 300000)
    (hm : ∀ i, 2 ≤ i → i ≤ 300000 → (m.testBit i = false ↔ Nat.Prime i)) :
    Valid (block d (x+1) m) (P ((x+2^d:ℕ):ℝ) - P x) := by
  rw [block,withVal_eq,word_eq]
  apply portion_valid hl _ _ _ hx hu
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,
    add_right_comm x 1 i]
  exact hm _ (by omega) (by omega)

end MWindow

namespace MWindow
open Mert A047802Blocks

def Goal (n : ℕ) : Prop :=
  -(3:ℝ)/1000 ≤ P n - Real.log ((n:ℝ)+1) + 133/100 ∧
  P n - Real.log (n:ℝ) + 133/100 ≤ 24/1000

theorem endpoint_sound (hl : BoundsLog) {x a y b : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (hy : y ≤ 300000)
    (hv : Valid a (P x)) (hw : Valid b (P y))
    (ok : endpoint x a y b = true) :
    ∀ n : ℕ, 2999 ≤ n → x < n → n ≤ y → Goal n := by
  intro n hn hxn hny
  simp only [endpoint,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hlow,hup⟩ := ok.resolve_left (by omega)
  have hlo' : (nHigh (y+1):ℝ) ≤ (↑(a%sep):ℝ) + 13330000000 := by exact_mod_cast hlow
  have hup' : (↑(b/sep):ℝ) + 13060000000 ≤ (nLog (x+1):ℝ) := by exact_mod_cast hup
  have hi := (hl (y+1) (by omega) (by omega)).2
  have lo := (hl (x+1) (by omega) (by omega)).1
  have za := hv.1
  have zb := hw.2
  have loghi := Real.log_le_log (show 0 < (n:ℝ)+1 by positivity)
    (show (n:ℝ)+1 ≤ ((y+1:ℕ):ℝ) by exact_mod_cast Nat.add_le_add_right hny 1)
  have loglo := Real.log_le_log (show 0 < ((x+1:ℕ):ℝ) by positivity)
    (show ((x+1:ℕ):ℝ) ≤ n by exact_mod_cast hxn)
  norm_num only [scale,Nat.cast_ofNat] at hi lo za zb
  constructor
  · linarith only [hi,hlo',za,loghi,P_mono hxn.le]
  · linarith only [lo,hup',zb,loglo,P_mono hny]

end MWindow

namespace MWindow
open Mert A047802Blocks

def Cert (x a y b : ℕ) : Prop :=
  Valid a (P x) → Valid b (P y) ∧ (∀ n : ℕ, 2999 ≤ n → x < n → n ≤ y → Goal n)

theorem Cert.join {x a y b t z : ℕ} (h : Cert x a y b) (h' : Cert y b t z) : Cert x a t z := by
  intro hv
  obtain ⟨hb,w⟩ := h hv
  obtain ⟨hz,w'⟩ := h' hb
  refine ⟨hz,?_⟩
  intro n hn hl hu
  by_cases hy : n ≤ y
  · exact w n hn hl hy
  exact w' n hn (by omega) hu

theorem chain_mono {m t z x a : ℕ} {D : List ℕ}
    (h : chain m t z D x a = true) : x ≤ t := by
  induction D generalizing x a with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.le
  | cons d D ih =>
    rw [chain,withVal_eq,withVal_eq,Bool.and_eq_true] at h
    exact (Nat.le_add_right _ _).trans (ih h.2)

theorem chain_valid {m t z x a : ℕ} {D : List ℕ}
    (hm : ∀ i, 2 ≤ i → i ≤ 300000 → (m.testBit i = false ↔ Nat.Prime i))
    (hx : 1 ≤ x) (ht : t ≤ 300000) (h : chain m t z D x a = true) : Cert x a t z := by
  induction D generalizing x a with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact fun hv => ⟨hv,fun n _ h1 h2 => False.elim (Nat.not_lt_of_ge h2 h1)⟩
  | cons d D ih =>
    rw [chain,withVal_eq,withVal_eq,Bool.and_eq_true] at h
    have hu := (chain_mono h.2).trans ht
    have hp : x < x+2^d := Nat.lt_add_of_pos_right (by positivity)
    apply Cert.join _ (ih (hx.trans hp.le) h.2)
    intro hv
    have hw := hv.add (block_valid nLog_bounds d x m hx hu hm)
    rw [add_sub_cancel] at hw
    exact ⟨hw, endpoint_sound nLog_bounds hx hp hu hv hw h.1⟩

set_option maxRecDepth 8192 in
theorem sieve_checked : sieveOK 300001 547 ps = true := by decide +kernel

theorem strip_valid {x a t z : ℕ} {D : List ℕ}
    (hx : 1 ≤ x) (ht : t ≤ 300000) (h : strip x a t z D = true) : Cert x a t z := by
  rw [strip,withVal_eq] at h
  exact chain_valid (fun i h2 hi => sieve_spec _ _ _ sieve_checked i h2 (by omega)) hx ht h

theorem start_valid : Valid 0 (P 1) := by
  rw [show P 1 = 0 by simp [P,Finset.sum_filter]]
  exact Valid.zero

end MWindow

namespace MWindow

open Finset Mert ArithmeticFunction A047802Blocks

/-- After removing the terms at primes, all remaining terms have the
unique form p^k with p ≤ 547 and 2 ≤ k ≤ 18. -/
private theorem offset_powers (t b : ℕ) (ht : t = 300000) (hb : b = 547) :
    M t - P t =
      ∑ v ∈ ((Icc 2 b ×ˢ Icc 2 18 : Finset (ℕ × ℕ)).filter
        fun v => v.1.Prime ∧ v.1 ^ v.2 ≤ t),
        Real.log (v.1 : ℝ) / (↑(v.1^v.2) : ℝ) := by
  trans ∑ n ∈ (Icc 1 t : Finset ℕ) with ¬ n.Prime ∧ IsPrimePow n,
    vonMangoldt n / (n:ℝ)
  · rw [M, P, Nat.floor_natCast,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    by_cases h : n.Prime
    · simp [h, vonMangoldt_apply_prime h]
    · by_cases hp : IsPrimePow n
      · simp [h,hp]
      · simp [h,hp,vonMangoldt_apply]
  symm
  refine Finset.sum_bij (fun v _ => v.1 ^ v.2) ?_ ?_ ?_ ?_
  · rintro ⟨p,k⟩ h
    simp only [mem_filter, mem_product, mem_Icc] at h ⊢
    obtain ⟨⟨⟨hl,_⟩, ⟨hk,_⟩⟩, hp, hu⟩ := h
    refine ⟨⟨Nat.one_le_pow _ _ (by omega), hu⟩, ?_, hp.isPrimePow.pow (by omega)⟩
    intro he
    have := (he.pow_eq_iff.mp (rfl : p ^ k = p ^ k)).2
    omega
  · rintro ⟨p,k⟩ hp ⟨q,j⟩ hq h
    simp only [mem_filter, mem_product, mem_Icc, Prod.mk.injEq] at hp hq h ⊢
    exact hp.2.1.pow_inj' hq.2.1 (by omega) (by omega) h
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨_,hu⟩, hn, p, k, hp, hk, rfl⟩ := hn
    have h := hp.nat_prime
    have k2 : 2 ≤ k := by
      by_contra hb
      obtain rfl : k = 1 := by omega
      exact hn (by simpa using h)
    have pmax : p ≤ b := by
      by_contra hb
      have := (Nat.pow_le_pow_left (by omega : 548 ≤ p) 2).trans
        ((Nat.pow_le_pow_right h.pos k2).trans hu)
      norm_num [ht] at this
    have kmax : k ≤ 18 := by
      by_contra hb
      have := (Nat.pow_le_pow_left h.two_le 19).trans
        ((Nat.pow_le_pow_right h.pos (by omega : 19 ≤ k)).trans hu)
      norm_num [ht] at this
    refine ⟨(p,k), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨h.two_le,pmax⟩,k2,kmax⟩, h,hu⟩
  · rintro ⟨p,k⟩ h
    simp only [mem_filter, mem_product, mem_Icc] at h
    change Real.log (p:ℝ) / (↑(p^k):ℝ) = vonMangoldt (p^k) / _
    rw [vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime h.2.1]

private def offset_span (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => offset_span f n + f (n+2)

private theorem valid_span (f : ℕ → ℕ) (g : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, 2 ≤ i → i ≤ n+1 → Valid (f i) (g i)) :
    Valid (offset_span f n) (∑ i ∈ Icc 2 (n+1), g i) := by
  induction n with
  | zero =>
    rw [Icc_eq_empty_of_lt (by decide : 0+1 < 2), Finset.sum_empty, offset_span]
    exact Valid.zero
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (show 2 ≤ n+1+1 by omega), offset_span]
    exact (ih (fun i hl hu => h i hl (by omega))).add (h (n+2) (by omega) le_rfl)

private def offset_factors : List ℕ := [2,3,5,7,11,13,17,19,23]
private def offset_mask : ℕ := cm 548 offset_factors

private theorem offset_sieve (p : ℕ) (hl : 2 ≤ p) (hu : p < 548) :
    offset_mask.testBit p = false ↔ p.Prime :=
  sieve_spec 548 23 offset_factors (by decide +kernel) p hl hu

private def offset_row (p : ℕ) : ℕ :=
  if offset_mask.testBit p = false then
    offset_span (fun k => withVal (p^k) fun d =>
      if d ≤ 300000 then nLog p / d + sep * ((nHigh p + d - 1) / d) else 0) 17
  else 0

private theorem offset_valid : Valid (offset_span offset_row 546) (M 300000 - P 300000) := by
  have h := offset_powers 300000 547 rfl rfl
  norm_num only [Nat.cast_ofNat] at h
  rw [h, sum_filter, sum_product]
  apply valid_span
  intro p hl hu
  simp only [offset_row, offset_sieve p hl (by omega)]
  by_cases hp : p.Prime
  · rw [if_pos hp]
    apply valid_span
    intro k _ _
    rw [withVal_eq]
    simp only [hp, true_and]
    by_cases h : p^k ≤ 300000
    · rw [if_pos h, if_pos h]
      exact valid_term nLog_bounds p (p^k) hl (by omega) (pow_pos hp.pos _)
    · rw [if_neg h, if_neg h]
      exact Valid.zero
  · simp only [hp, false_and, if_false, Finset.sum_const_zero]
    exact Valid.zero

private theorem offset_code : offset_span offset_row 546 = 8283858329597924738686 := by
  decide +kernel

theorem offset : (750:ℝ)/1000 ≤ M 300000 - P 300000 ∧ M 300000 - P 300000 ≤ 756/1000 := by
  have h := offset_valid
  rw [offset_code] at h
  norm_num [Valid, sep, scale] at h
  constructor <;> linarith only [h.1,h.2]

end MWindow

namespace MWindow
open Mert
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub0 : strip 1 0 4277 77535767892433879027087 [11, 9, 8, 7, 5, 4, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 5, 4, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 3, 4, 3, 3, 4, 4, 4, 4, 4, 5, 4, 4, 5, 4, 4, 4, 5, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 4, 3, 4, 3] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub1 : strip 4277 77535767892433879027087 7909 84184089713570936617116 [3, 3, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 5, 5, 5, 5, 5, 5, 6, 5, 5, 6, 6, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub2 : strip 7909 84184089713570936617116 12389 89050203162474767720746 [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 6, 6, 7, 7, 6, 6, 7, 7, 7, 7, 7, 7, 6, 6, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub3 : strip 12389 89050203162474767720746 16805 92410400921785943463384 [6, 6, 6, 6, 7, 7, 6, 7, 7, 7, 7, 7, 6, 6, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub4 : strip 16805 92410400921785943463384 21221 94968114700071262445752 [7, 7, 7, 7, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 7, 7, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 6, 7, 7] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub5 : strip 21221 94968114700071262445752 25637 97039595698618176822144 [7, 7, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub6 : strip 25637 97039595698618176822144 30053 98766374898035141814171 [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub7 : strip 30053 98766374898035141814171 34533 100323371985803595891331 [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 7, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 7, 7, 7] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub8 : strip 34533 100323371985803595891331 39013 101638852719961623636401 [8, 8, 7, 8, 7, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 7, 7, 8, 8, 7, 7, 7, 7, 7, 7, 7] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub9 : strip 39013 101638852719961623636401 43365 102817022515686836830212 [7, 7, 7, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub10 : strip 43365 102817022515686836830212 47845 103877909862386053888179 [8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub11 : strip 47845 103877909862386053888179 52197 104841343403332140105974 [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 7, 7, 7, 7, 7, 7, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub12 : strip 52197 104841343403332140105974 56549 105720939259626044018407 [8, 7, 8, 7, 7, 8, 7, 7, 7, 8, 8, 7, 7, 7, 8, 8, 7, 7, 7, 7, 7, 7, 8, 7, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub13 : strip 56549 105720939259626044018407 60901 106546156738669771519646 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub14 : strip 60901 106546156738669771519646 65381 107302763935676214310499 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub15 : strip 65381 107302763935676214310499 69861 108019584626032872018064 [8, 8, 8, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 7] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub16 : strip 69861 108019584626032872018064 74213 108697684834641386066005 [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub17 : strip 74213 108697684834641386066005 78565 109320968215946938324027 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub18 : strip 78565 109320968215946938324027 82917 109927194755723041808963 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub19 : strip 82917 109927194755723041808963 87269 110471389108956362035810 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub20 : strip 87269 110471389108956362035810 91621 111009631891510432328248 [8, 8, 8, 8, 8, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub21 : strip 91621 111009631891510432328248 95973 111537033645545272545051 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub22 : strip 95973 111537033645545272545051 100325 112008306862601794405384 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub23 : strip 100325 112008306862601794405384 104677 112472646207489833615095 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub24 : strip 104677 112472646207489833615095 109029 112920731612721933789295 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub25 : strip 109029 112920731612721933789295 113381 113352621519540134531091 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub26 : strip 113381 113352621519540134531091 117733 113757364186300870015410 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub27 : strip 117733 113757364186300870015410 122085 114162634643931705898597 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub28 : strip 122085 114162634643931705898597 126437 114546713136439000439363 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub29 : strip 126437 114546713136439000439363 130789 114922826050932608709335 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub30 : strip 130789 114922826050932608709335 135141 115272107042213853982113 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub31 : strip 135141 115272107042213853982113 139493 115631248096431724363307 [8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub32 : strip 139493 115631248096431724363307 143845 115968233765950004500303 [9, 9, 8, 9, 9, 9, 9, 9, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub33 : strip 143845 115968233765950004500303 148197 116286969122445395552888 [9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub34 : strip 148197 116286969122445395552888 152549 116619088517326367226643 [8, 8, 8, 8, 8, 8, 9, 9, 8, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub35 : strip 152549 116619088517326367226643 156645 116903832070527288185738 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub36 : strip 156645 116903832070527288185738 160741 117187589999514837286478 [9, 9, 9, 9, 9, 8, 8, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub37 : strip 160741 117187589999514837286478 165093 117475143201848426108052 [9, 9, 9, 8, 8, 9, 8, 8, 8, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub38 : strip 165093 117475143201848426108052 169445 117748722853841108647662 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub39 : strip 169445 117748722853841108647662 173797 118032953262766322825265 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub40 : strip 173797 118032953262766322825265 178149 118300887673516812241576 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub41 : strip 178149 118300887673516812241576 182501 118571063490397571577892 [8, 8, 8, 8, 8, 8, 8, 9, 9, 8, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub42 : strip 182501 118571063490397571577892 186853 118837478062717659263752 [8, 8, 8, 8, 9, 8, 8, 8, 8, 8, 8, 8, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub43 : strip 186853 118837478062717659263752 190949 119075789807225557445872 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub44 : strip 190949 119075789807225557445872 195045 119306706748897446070118 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub45 : strip 195045 119306706748897446070118 199141 119537279411488445160093 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub46 : strip 199141 119537279411488445160093 203493 119771382348630515297260 [9, 9, 9, 9, 8, 8, 8, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub47 : strip 203493 119771382348630515297260 207589 119991204167944529464485 [9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub48 : strip 207589 119991204167944529464485 211685 120214208672099213908100 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub49 : strip 211685 120214208672099213908100 215781 120416234861632796869288 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub50 : strip 215781 120416234861632796869288 219877 120624026895640000557328 [9, 9, 9, 8, 9, 8, 8, 8, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub51 : strip 219877 120624026895640000557328 223973 120826526517288318250278 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub52 : strip 223973 120826526517288318250278 228069 121023273939402315928924 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub53 : strip 228069 121023273939402315928924 232165 121229204933431274500103 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub54 : strip 232165 121229204933431274500103 236261 121409713270291424410545 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub55 : strip 236261 121409713270291424410545 240613 121607260753140885651008 [9, 9, 9, 8, 8, 8, 9, 8, 8, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub56 : strip 240613 121607260753140885651008 244965 121810539757009483303716 [8, 8, 8, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub57 : strip 244965 121810539757009483303716 249061 121995672747528202798260 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub58 : strip 249061 121995672747528202798260 253157 122172073241876768542294 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub59 : strip 253157 122172073241876768542294 257253 122345887836609407415576 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub60 : strip 257253 122345887836609407415576 261349 122517177622791181963745 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub61 : strip 261349 122517177622791181963745 265445 122687023220241080722403 [9, 9, 9, 9, 8, 9, 9, 8, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub62 : strip 265445 122687023220241080722403 269541 122864240153650317394433 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub63 : strip 269541 122864240153650317394433 273637 123026858476452884465590 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub64 : strip 273637 123026858476452884465590 277733 123190237367732268604284 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub65 : strip 277733 123190237367732268604284 281829 123352372818013264850334 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub66 : strip 281829 123352372818013264850334 285925 123510920603634266600925 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub67 : strip 285925 123510920603634266600925 290021 123661122099842906155584 [9, 9, 9, 9, 9, 9, 9, 9] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub68 : strip 290021 123661122099842906155584 294373 123822626511813418859121 [9, 9, 9, 9, 9, 9, 9, 9, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub69 : strip 294373 123822626511813418859121 298725 123979125200285895398100 [9, 9, 9, 8, 8, 8, 8, 9, 8, 8, 8, 8, 8] = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sub70 : strip 298725 123979125200285895398100 300000 124023119797419927215689 [8, 8, 8, 8, 7, 6, 5, 4, 3, 1, 0] = true := by exact of_decide_eq_true rfl
theorem w0 : Cert 1 0 4277 77535767892433879027087 := strip_valid (by decide) (by decide) sub0
theorem w1 : Cert 4277 77535767892433879027087 7909 84184089713570936617116 := strip_valid (by decide) (by decide) sub1
theorem w2 : Cert 7909 84184089713570936617116 12389 89050203162474767720746 := strip_valid (by decide) (by decide) sub2
theorem w3 : Cert 12389 89050203162474767720746 16805 92410400921785943463384 := strip_valid (by decide) (by decide) sub3
theorem w4 : Cert 16805 92410400921785943463384 21221 94968114700071262445752 := strip_valid (by decide) (by decide) sub4
theorem w5 : Cert 21221 94968114700071262445752 25637 97039595698618176822144 := strip_valid (by decide) (by decide) sub5
theorem w6 : Cert 25637 97039595698618176822144 30053 98766374898035141814171 := strip_valid (by decide) (by decide) sub6
theorem w7 : Cert 30053 98766374898035141814171 34533 100323371985803595891331 := strip_valid (by decide) (by decide) sub7
theorem w8 : Cert 34533 100323371985803595891331 39013 101638852719961623636401 := strip_valid (by decide) (by decide) sub8
theorem w9 : Cert 39013 101638852719961623636401 43365 102817022515686836830212 := strip_valid (by decide) (by decide) sub9
theorem w10 : Cert 43365 102817022515686836830212 47845 103877909862386053888179 := strip_valid (by decide) (by decide) sub10
theorem w11 : Cert 47845 103877909862386053888179 52197 104841343403332140105974 := strip_valid (by decide) (by decide) sub11
theorem w12 : Cert 52197 104841343403332140105974 56549 105720939259626044018407 := strip_valid (by decide) (by decide) sub12
theorem w13 : Cert 56549 105720939259626044018407 60901 106546156738669771519646 := strip_valid (by decide) (by decide) sub13
theorem w14 : Cert 60901 106546156738669771519646 65381 107302763935676214310499 := strip_valid (by decide) (by decide) sub14
theorem w15 : Cert 65381 107302763935676214310499 69861 108019584626032872018064 := strip_valid (by decide) (by decide) sub15
theorem w16 : Cert 69861 108019584626032872018064 74213 108697684834641386066005 := strip_valid (by decide) (by decide) sub16
theorem w17 : Cert 74213 108697684834641386066005 78565 109320968215946938324027 := strip_valid (by decide) (by decide) sub17
theorem w18 : Cert 78565 109320968215946938324027 82917 109927194755723041808963 := strip_valid (by decide) (by decide) sub18
theorem w19 : Cert 82917 109927194755723041808963 87269 110471389108956362035810 := strip_valid (by decide) (by decide) sub19
theorem w20 : Cert 87269 110471389108956362035810 91621 111009631891510432328248 := strip_valid (by decide) (by decide) sub20
theorem w21 : Cert 91621 111009631891510432328248 95973 111537033645545272545051 := strip_valid (by decide) (by decide) sub21
theorem w22 : Cert 95973 111537033645545272545051 100325 112008306862601794405384 := strip_valid (by decide) (by decide) sub22
theorem w23 : Cert 100325 112008306862601794405384 104677 112472646207489833615095 := strip_valid (by decide) (by decide) sub23
theorem w24 : Cert 104677 112472646207489833615095 109029 112920731612721933789295 := strip_valid (by decide) (by decide) sub24
theorem w25 : Cert 109029 112920731612721933789295 113381 113352621519540134531091 := strip_valid (by decide) (by decide) sub25
theorem w26 : Cert 113381 113352621519540134531091 117733 113757364186300870015410 := strip_valid (by decide) (by decide) sub26
theorem w27 : Cert 117733 113757364186300870015410 122085 114162634643931705898597 := strip_valid (by decide) (by decide) sub27
theorem w28 : Cert 122085 114162634643931705898597 126437 114546713136439000439363 := strip_valid (by decide) (by decide) sub28
theorem w29 : Cert 126437 114546713136439000439363 130789 114922826050932608709335 := strip_valid (by decide) (by decide) sub29
theorem w30 : Cert 130789 114922826050932608709335 135141 115272107042213853982113 := strip_valid (by decide) (by decide) sub30
theorem w31 : Cert 135141 115272107042213853982113 139493 115631248096431724363307 := strip_valid (by decide) (by decide) sub31
theorem w32 : Cert 139493 115631248096431724363307 143845 115968233765950004500303 := strip_valid (by decide) (by decide) sub32
theorem w33 : Cert 143845 115968233765950004500303 148197 116286969122445395552888 := strip_valid (by decide) (by decide) sub33
theorem w34 : Cert 148197 116286969122445395552888 152549 116619088517326367226643 := strip_valid (by decide) (by decide) sub34
theorem w35 : Cert 152549 116619088517326367226643 156645 116903832070527288185738 := strip_valid (by decide) (by decide) sub35
theorem w36 : Cert 156645 116903832070527288185738 160741 117187589999514837286478 := strip_valid (by decide) (by decide) sub36
theorem w37 : Cert 160741 117187589999514837286478 165093 117475143201848426108052 := strip_valid (by decide) (by decide) sub37
theorem w38 : Cert 165093 117475143201848426108052 169445 117748722853841108647662 := strip_valid (by decide) (by decide) sub38
theorem w39 : Cert 169445 117748722853841108647662 173797 118032953262766322825265 := strip_valid (by decide) (by decide) sub39
theorem w40 : Cert 173797 118032953262766322825265 178149 118300887673516812241576 := strip_valid (by decide) (by decide) sub40
theorem w41 : Cert 178149 118300887673516812241576 182501 118571063490397571577892 := strip_valid (by decide) (by decide) sub41
theorem w42 : Cert 182501 118571063490397571577892 186853 118837478062717659263752 := strip_valid (by decide) (by decide) sub42
theorem w43 : Cert 186853 118837478062717659263752 190949 119075789807225557445872 := strip_valid (by decide) (by decide) sub43
theorem w44 : Cert 190949 119075789807225557445872 195045 119306706748897446070118 := strip_valid (by decide) (by decide) sub44
theorem w45 : Cert 195045 119306706748897446070118 199141 119537279411488445160093 := strip_valid (by decide) (by decide) sub45
theorem w46 : Cert 199141 119537279411488445160093 203493 119771382348630515297260 := strip_valid (by decide) (by decide) sub46
theorem w47 : Cert 203493 119771382348630515297260 207589 119991204167944529464485 := strip_valid (by decide) (by decide) sub47
theorem w48 : Cert 207589 119991204167944529464485 211685 120214208672099213908100 := strip_valid (by decide) (by decide) sub48
theorem w49 : Cert 211685 120214208672099213908100 215781 120416234861632796869288 := strip_valid (by decide) (by decide) sub49
theorem w50 : Cert 215781 120416234861632796869288 219877 120624026895640000557328 := strip_valid (by decide) (by decide) sub50
theorem w51 : Cert 219877 120624026895640000557328 223973 120826526517288318250278 := strip_valid (by decide) (by decide) sub51
theorem w52 : Cert 223973 120826526517288318250278 228069 121023273939402315928924 := strip_valid (by decide) (by decide) sub52
theorem w53 : Cert 228069 121023273939402315928924 232165 121229204933431274500103 := strip_valid (by decide) (by decide) sub53
theorem w54 : Cert 232165 121229204933431274500103 236261 121409713270291424410545 := strip_valid (by decide) (by decide) sub54
theorem w55 : Cert 236261 121409713270291424410545 240613 121607260753140885651008 := strip_valid (by decide) (by decide) sub55
theorem w56 : Cert 240613 121607260753140885651008 244965 121810539757009483303716 := strip_valid (by decide) (by decide) sub56
theorem w57 : Cert 244965 121810539757009483303716 249061 121995672747528202798260 := strip_valid (by decide) (by decide) sub57
theorem w58 : Cert 249061 121995672747528202798260 253157 122172073241876768542294 := strip_valid (by decide) (by decide) sub58
theorem w59 : Cert 253157 122172073241876768542294 257253 122345887836609407415576 := strip_valid (by decide) (by decide) sub59
theorem w60 : Cert 257253 122345887836609407415576 261349 122517177622791181963745 := strip_valid (by decide) (by decide) sub60
theorem w61 : Cert 261349 122517177622791181963745 265445 122687023220241080722403 := strip_valid (by decide) (by decide) sub61
theorem w62 : Cert 265445 122687023220241080722403 269541 122864240153650317394433 := strip_valid (by decide) (by decide) sub62
theorem w63 : Cert 269541 122864240153650317394433 273637 123026858476452884465590 := strip_valid (by decide) (by decide) sub63
theorem w64 : Cert 273637 123026858476452884465590 277733 123190237367732268604284 := strip_valid (by decide) (by decide) sub64
theorem w65 : Cert 277733 123190237367732268604284 281829 123352372818013264850334 := strip_valid (by decide) (by decide) sub65
theorem w66 : Cert 281829 123352372818013264850334 285925 123510920603634266600925 := strip_valid (by decide) (by decide) sub66
theorem w67 : Cert 285925 123510920603634266600925 290021 123661122099842906155584 := strip_valid (by decide) (by decide) sub67
theorem w68 : Cert 290021 123661122099842906155584 294373 123822626511813418859121 := strip_valid (by decide) (by decide) sub68
theorem w69 : Cert 294373 123822626511813418859121 298725 123979125200285895398100 := strip_valid (by decide) (by decide) sub69
theorem w70 : Cert 298725 123979125200285895398100 300000 124023119797419927215689 := strip_valid (by decide) (by decide) sub70

theorem whole : Cert 1 0 300000 124023119797419927215689 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join w0 w1) (Cert.join w2 w3)) (Cert.join (Cert.join w4 w5) (Cert.join w6 w7))) (Cert.join (Cert.join (Cert.join w8 w9) (Cert.join w10 w11)) (Cert.join (Cert.join w12 w13) (Cert.join w14 (Cert.join w15 w16))))) (Cert.join (Cert.join (Cert.join (Cert.join w17 w18) (Cert.join w19 w20)) (Cert.join (Cert.join w21 w22) (Cert.join w23 (Cert.join w24 w25)))) (Cert.join (Cert.join (Cert.join w26 w27) (Cert.join w28 w29)) (Cert.join (Cert.join w30 w31) (Cert.join w32 (Cert.join w33 w34)))))) (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join w35 w36) (Cert.join w37 w38)) (Cert.join (Cert.join w39 w40) (Cert.join w41 (Cert.join w42 w43)))) (Cert.join (Cert.join (Cert.join w44 w45) (Cert.join w46 w47)) (Cert.join (Cert.join w48 w49) (Cert.join w50 (Cert.join w51 w52))))) (Cert.join (Cert.join (Cert.join (Cert.join w53 w54) (Cert.join w55 w56)) (Cert.join (Cert.join w57 w58) (Cert.join w59 (Cert.join w60 w61)))) (Cert.join (Cert.join (Cert.join w62 w63) (Cert.join w64 w65)) (Cert.join (Cert.join w66 w67) (Cert.join w68 (Cert.join w69 w70)))))))

theorem window (n : ℕ) (hl : 2999 ≤ n) (hu : n ≤ 300000) :
    -(3:ℝ)/1000 ≤ P n - Real.log ((n:ℝ)+1) + 133/100 ∧
    P n - Real.log (n:ℝ) + 133/100 ≤ 24/1000 :=
  (whole (by simpa only [Nat.cast_one] using start_valid)).2 n hl (by omega) hu

end MWindow

/-! ## Checking the two envelopes -/

namespace Mert

def mask (n : ℕ) := (1 <<< (56*n)) - 1
def series (L d : ℕ) := mask ((L / d + 1)*d) / mask d
def base (L s d : ℕ) := series L d <<< (56*(d-1-s%d))
def agg (L s : ℕ) (A : List Coeff) (v : Coeff → ℕ) :=
  (A.map (fun c => v c * c.d * base L s c.d)).sum % (1 <<< (56*L))
def before (L s : ℕ) (T : List Cut) (v : Cut → ℕ) :=
  ((T.map (fun z => if z.t ≤ s+L then (v z) <<< (56*(z.t-(s+1))) else 0)).sum * series L 1)
    % (1 <<< (56*L))
def hold {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

def wide : ℕ := 2^72
def pairG (p m : ℕ) := m + wide * p
def stepG (k jp jm ep em g : ℕ) : ℕ :=
  let p := (g / wide) + jp/k
  let m := (g % wide) + jm/k
  if (k+1)*(10000000010000 + m + k) ≤ (k+1)*p + ep ∧
     (k+1)*(p + k) ≤ (k+1)*(9999999990000 + m) + em then pairG p m
  else 0

def walk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,s,jp,jm,ep,em,g => stepG (s+1) jp jm ep em g
  | n+1,s,jp,jm,ep,em,g =>
    let w := 2^n
    hold (walk n s (jp &&& mask w) (jm &&& mask w) (ep &&& mask w) (em &&& mask w) g) fun h =>
      if h = 0 then 0
      else walk n (s+w) (jp >>> (56*w)) (jm >>> (56*w)) (ep >>> (56*w)) (em >>> (56*w)) h

def verify (n s gp gm : ℕ) (A : List Coeff) (T : List Cut) : ℕ :=
  let L := 2^n
  hold (agg L s A Coeff.p) fun jp =>
  hold (agg L s A Coeff.m) fun jm =>
  hold (before L s T Cut.p) fun ep =>
  hold (before L s T Cut.m) fun em =>
  walk n s jp jm ep em (pairG gp gm)
end Mert

namespace Mert
open Finset
def radix : ℕ := 2^56
theorem radix_pos : 0 < radix := by decide
theorem radix_big : 1 < radix := by decide

/-- Pack L integer fields of 56 bits into one natural number. -/
def pack (L : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range L, f i * radix^i

theorem pack_congr {L : ℕ} {f g : ℕ → ℕ} (h : ∀ i < L, f i = g i) :
    pack L f = pack L g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem pack_add (L : ℕ) (f g : ℕ → ℕ) :
    pack L (fun i => f i + g i) = pack L f + pack L g := by
  simp only [pack, add_mul, sum_add_distrib]

theorem pack_mul (L c : ℕ) (f : ℕ → ℕ) :
    pack L (fun i => c * f i) = c * pack L f := by
  simp only [pack, mul_assoc, mul_sum]

theorem pack_split (L R : ℕ) (f : ℕ → ℕ) :
    pack (L+R) f = pack L f + radix ^ L * pack R (fun i => f (L+i)) := by
  simp only [pack, sum_range_add, mul_sum, pow_add]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem pack_lt {L : ℕ} {f : ℕ → ℕ} (h : ∀ i < L, f i < radix) :
    pack L f < radix^L := by
  induction L with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, sum_range_succ, pow_succ]
    have hn := ih (fun i hi => h i (by omega))
    change pack n f + _ < _
    have ht := Nat.mul_le_mul_right (radix ^ n) (show f n + 1 ≤ radix from h n (by omega))
    rw [add_mul, one_mul, mul_comm radix] at ht
    omega

theorem pack_mod {L R : ℕ} {f : ℕ → ℕ} (hLR : L ≤ R) (h : ∀ i < L, f i < radix) :
    pack R f % (radix^L) = pack L f := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hLR
  rw [pack_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt h)]

theorem pack_div {L R : ℕ} {f : ℕ → ℕ} (h : ∀ i < L, f i < radix) :
    pack (L+R) f / (radix^L) = pack R (fun i => f (L+i)) := by
  rw [pack_split, Nat.add_mul_div_left _ _ (pow_pos radix_pos _),
    Nat.div_eq_of_lt (pack_lt h), zero_add]

theorem pack_digit {L i : ℕ} {f : ℕ → ℕ} (hi : i < L) (h : ∀ j < L, f j < radix) :
    (pack L f / radix^i) % radix = f i := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ L from hi)
  rw [add_assoc,add_comm 1] at hr
  subst L
  rw [pack_div (fun j hj => h j (by omega))]
  have hh := pack_mod (f := fun j => f (i+j)) (L := 1) (R := r+1)
    (by omega) (fun j hj => h _ (by omega))
  simpa [pack] using hh

theorem mask_eq (n : ℕ) : mask n = radix^n-1 := by
  simp [mask,radix,Nat.shiftLeft_eq,pow_mul]

theorem geom_eq {d : ℕ} (hd : 0 < d) (n : ℕ) :
    mask (n*d) / mask d = ∑ j ∈ range n, radix^(d*j) := by
  have hp := one_lt_pow₀ radix_big hd.ne'
  rw [mask_eq, mask_eq, mul_comm n d, pow_mul]
  have h := geom_sum_mul_add (radix^d-1) n
  rw [Nat.sub_add_cancel hp.le] at h
  simp_rw [pow_mul]
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem geom_one (L : ℕ) : mask L / mask 1 = pack L (fun _ => 1) := by
  simpa [pack] using geom_eq (d:=1) (by decide) L

theorem pack_modEq {L : ℕ} {R : ℕ} (hLR : L ≤ R) (f : ℕ → ℕ) :
    pack R f ≡ pack L f [MOD radix^L] := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hLR
  rw [pack_split]
  exact Nat.add_mul_mod_self_left _ _ _

theorem series_one (L : ℕ) : series L 1 ≡ pack L (fun _ => 1) [MOD radix^L] := by
  simp only [series,Nat.div_one,mul_one,geom_one]
  exact pack_modEq (by omega) _

/-- An impulse at position t produces the indicator i ≥ t by convolution. -/
theorem pack_step (L t : ℕ) : radix^t * series L 1 ≡
    pack L (fun i => if t ≤ i then 1 else 0) [MOD radix^L] := by
  let f := fun i => if t ≤ i then (1:ℕ) else 0
  have h0 : pack t f = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [f,not_le.mpr (mem_range.mp hi)]
  have he : pack (t+L) f = radix^t * pack L (fun _ => 1) := by
    rw [pack_split, h0, zero_add]
    simp [f]
  apply ((series_one L).mul_left (radix^t)).trans
  rw [← he]
  exact pack_modEq (by omega) f

theorem modEq_sum {I : Type} (s : Finset I) {n : ℕ} (f g : I → ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem pack_indicator (L t : ℕ) :
    radix^t ≡ pack L (fun i => if i = t then 1 else 0) [MOD radix^L] := by
  by_cases ht : t < L
  · simp [pack,ht,Nat.ModEq]
  · have h : radix^L ∣ radix^t := pow_dvd_pow radix (by omega)
    simp [pack,ht,Nat.ModEq,Nat.mod_eq_zero_of_dvd h]

theorem pack_base (L s d : ℕ) (hd : 0 < d) :
    base L s d ≡ pack L (fun i => if d ∣ s+i+1 then 1 else 0) [MOD radix^L] := by
  let W := range (L/d+1)
  let t (j : ℕ) := d*j + (d-1-s%d)
  let f (j i : ℕ) := if i = t j then (1:ℕ) else 0
  have ht (j : ℕ) : s + t j + 1 = d * (s/d + 1 + j) := by
    have := Nat.mod_lt s hd
    have := Nat.div_add_mod s d
    unfold t
    rw [mul_add,mul_add,mul_one]
    omega
  have hg : base L s d = ∑ j ∈ W, radix^(t j) := by
    rw [base, Nat.shiftLeft_eq, series, geom_eq hd, sum_mul]
    simp only [W,t,pow_add,radix,pow_mul]
  have hp : pack L (fun i => if d ∣ s+i+1 then 1 else 0) =
      (∑ j ∈ W, pack L (f j)) := by
    trans pack L (fun i => ∑ j ∈ W, f j i)
    · apply pack_congr
      intro i hi
      by_cases hv : d ∣ s+i+1
      · rw [if_pos hv]
        obtain ⟨q,hq⟩ := hv
        have hle : s/d+1 ≤ q := by
          by_contra! h
          have hh := Nat.mul_le_mul_left d (show q ≤ s/d by omega)
          have := Nat.div_add_mod s d
          omega
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
        have he : i = t j := by have := ht j; omega
        have hj : j ∈ W := by
          have h1 : j ≤ L/d := (Nat.le_div_iff_mul_le hd).mpr (by
            rw [mul_comm]
            unfold t at he
            omega)
          exact mem_range.mpr (by omega)
        rw [sum_eq_single_of_mem j hj]
        · simp [f,he]
        · intro b _ hb
          have hh : i ≠ t b := by
            intro eq
            apply hb
            have hh : d*b = d*j := by unfold t at eq he; omega
            exact Nat.eq_of_mul_eq_mul_left hd hh
          simp [f,hh]
      · rw [if_neg hv]
        symm
        apply sum_eq_zero
        intro j _
        have hh : i ≠ t j := fun eq => hv ⟨_,eq.symm ▸ ht j⟩
        simp [f,hh]
    simp only [pack,sum_mul]
    rw [sum_comm]
  rw [hg,hp]
  exact modEq_sum W _ _ (fun j _ => pack_indicator L (t j))

theorem pack_and (L : ℕ) (f : ℕ → ℕ) (h : ∀ i < L, f i < radix) :
    (pack (L+L) f &&& mask L) = pack L f := by
  rw [mask_eq,radix,←pow_mul,Nat.and_two_pow_sub_one_eq_mod, pow_mul]
  exact pack_mod (by omega) h

theorem pack_shr (L : ℕ) (f : ℕ → ℕ) (h : ∀ i < L, f i < radix) :
    (pack (L+L) f >>> (56*L)) = pack L (fun i => f (L+i)) := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  exact pack_div h
end Mert

namespace Mert
open Finset

def jump (A : List Coeff) (v : Coeff → ℕ) (k : ℕ) : ℕ :=
  (A.map fun c => if c.d ∣ k then v c * c.d else 0).sum

theorem jump_le (A : List Coeff) (v : Coeff → ℕ) (hv : ∀ c, v c ≤ c.p + c.m) (k : ℕ) :
    jump A v k ≤ (A.map fun c => c.d * (c.p + c.m)).sum := by
  induction A with
  | nil => simp [jump]
  | cons c A ih =>
    simp only [jump,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    split
    · rw [mul_comm]
      exact Nat.mul_le_mul_left c.d (hv c)
    · exact Nat.zero_le _

theorem jump_lt (v : Coeff → ℕ) (hv : ∀ c, v c ≤ c.p + c.m) (k : ℕ) :
    jump AA v k < radix := by
  exact lt_of_le_of_lt (jump_le AA v hv k) (lt_of_le_of_lt AA_weight (by decide))

theorem agg_modEq (L s : ℕ) (A : List Coeff) (v : Coeff → ℕ)
    (hd : ∀ c ∈ A, 1 ≤ c.d) :
    (A.map (fun c => v c * c.d * base L s c.d)).sum ≡
      pack L (fun i => jump A v (s+i+1)) [MOD radix^L] := by
  induction A with
  | nil => simp [jump,pack,Nat.ModEq]
  | cons c A ih =>
    simp only [List.forall_mem_cons] at hd
    simp only [List.map_cons,List.sum_cons,jump]
    rw [pack_add]
    refine Nat.ModEq.add ?_ (ih hd.2)
    have h := (pack_base L s c.d hd.1).mul_left (v c * c.d)
    rw [← pack_mul] at h
    simpa only [mul_ite,mul_zero,mul_one] using h

theorem agg_spec (L s : ℕ) (v : Coeff → ℕ) (hv : ∀ c, v c ≤ c.p + c.m) :
    agg L s AA v = pack L (fun i => jump AA v (s+i+1)) := by
  have h := agg_modEq L s AA v (fun c hc => (AA_bounds c hc).1)
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (pack_lt (f:=fun i => jump AA v (s+i+1)) (L:=L)
    (fun _ _ => jump_lt v hv _))] at h
  simpa only [agg,Nat.shiftLeft_eq,one_mul,radix,pow_mul] using h

theorem cut_impulse (L s : ℕ) (z : Cut) (v : Cut → ℕ) :
    (if z.t ≤ s+L then v z <<< (56*(z.t-(s+1))) else 0) * series L 1 ≡
      pack L (fun i => if z.t ≤ s+i+1 then v z else 0) [MOD radix^L] := by
  split
  · rw [Nat.shiftLeft_eq, mul_assoc]
    have he : pack L (fun i => if z.t ≤ s+i+1 then v z else 0) =
        v z * pack L (fun i => if z.t-(s+1) ≤ i then 1 else 0) := by
      rw [← pack_mul]
      apply pack_congr
      intro i _
      simp [show z.t-(s+1) ≤ i ↔ z.t ≤ s+i+1 by omega]
    rw [he]
    simpa only [radix,pow_mul] using (pack_step L (z.t-(s+1))).mul_left (v z)
  · have he : pack L (fun i => if z.t ≤ s+i+1 then v z else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      dsimp only
      rw [if_neg (by omega),zero_mul]
    rw [he, zero_mul]

theorem before_modEq (L s : ℕ) (T : List Cut) (v : Cut → ℕ) :
    (T.map (fun z => if z.t ≤ s+L then (v z) <<< (56*(z.t-(s+1))) else 0)).sum * series L 1 ≡
      pack L (fun i => (T.map fun z => if z.t ≤ s+i+1 then v z else 0).sum) [MOD radix^L] := by
  induction T with
  | nil => simp [pack,Nat.ModEq]
  | cons z T ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    rw [pack_add]
    exact (cut_impulse L s z v).add ih

theorem cutNat_lt (v : Cut → ℕ) (hv : (TT.map v).sum = 852000000000000) (k : ℕ) :
    cutNat v k < radix := by
  refine lt_of_le_of_lt ?_ (show (TT.map v).sum < radix by rw [hv]; decide)
  unfold cutNat
  suffices hh : ∀ T : List Cut, (T.map fun z => if z.t ≤ k then v z else 0).sum ≤
      (T.map v).sum from hh TT
  intro T
  induction T with
  | nil => simp
  | cons z T ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by split <;> omega) ih

theorem before_spec (L s : ℕ) (v : Cut → ℕ) (hv : (TT.map v).sum = 852000000000000) :
    before L s TT v = pack L (fun i => cutNat v (s+i+1)) := by
  have h := before_modEq L s TT v
  unfold Nat.ModEq at h
  change _ = (pack L (fun i => cutNat v (s+i+1))) % radix^L at h
  rw [Nat.mod_eq_of_lt (pack_lt (f:=fun i => cutNat v (s+i+1)) (L:=L)
    (fun _ _ => cutNat_lt v hv _))] at h
  simpa only [before,Nat.shiftLeft_eq,one_mul,radix,pow_mul] using h

def prefixG (v : Coeff → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, jump AA v (i+1) / (i+1)

theorem prefixG_succ (v : Coeff → ℕ) (k : ℕ) :
    prefixG v (k+1) = prefixG v k + jump AA v (k+1) / (k+1) :=
  sum_range_succ _ k

theorem prefixG_lt (v : Coeff → ℕ) (hv : ∀ c, v c ≤ c.p + c.m)
    (k : ℕ) (hk : k ≤ 51200) : prefixG v k < wide := by
  calc
    _ ≤ ∑ _ ∈ range k, 1669600000000000 :=
      sum_le_sum fun i _ =>
        (Nat.div_le_self _ _).trans ((jump_le AA v hv _).trans AA_weight)
    _ = k * 1669600000000000 := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 51200 * 1669600000000000 := Nat.mul_le_mul_right _ hk
    _ < wide := by decide
end Mert

namespace Mert

def Good (k : ℕ) : Prop :=
  (k+1)*(10000000010000 + prefixG Coeff.m k + k) ≤ (k+1)*prefixG Coeff.p k + cutNat Cut.p k ∧
  (k+1)*(prefixG Coeff.p k + k) ≤ (k+1)*(9999999990000 + prefixG Coeff.m k) + cutNat Cut.m k

def state (k : ℕ) : ℕ := pairG (prefixG Coeff.p k) (prefixG Coeff.m k)

def scan (n s g : ℕ) : ℕ :=
  walk n s
    (pack (2^n) (fun i => jump AA Coeff.p (s+i+1)))
    (pack (2^n) (fun i => jump AA Coeff.m (s+i+1)))
    (pack (2^n) (fun i => cutNat Cut.p (s+i+1)))
    (pack (2^n) (fun i => cutNat Cut.m (s+i+1))) g

theorem hold_eq {α : Type} (m : ℕ) (f : ℕ → α) : hold m f = f m := rfl

theorem verify_eq (n s a b : ℕ) :
    verify n s a b AA TT = scan n s (pairG a b) := by
  simp only [verify,hold_eq,scan]
  rw [agg_spec _ _ _ (fun c => Nat.le_add_right _ _),
      agg_spec _ _ _ (fun c => Nat.le_add_left _ _),
      before_spec _ _ _ TT_parts.1,before_spec _ _ _ TT_parts.2]

theorem pack_one (f : ℕ → ℕ) : pack 1 f = f 0 := by simp [pack]

theorem scan_zero (s : ℕ) (hs : s ≤ 51200) (hn : scan 0 s (state s) ≠ 0) :
    scan 0 s (state s) = state (s+1) ∧ Good (s+1) := by
  have hw : 0 < wide := by decide
  have hm := prefixG_lt Coeff.m (fun c => Nat.le_add_left _ _) s hs
  have hp : state s / wide = prefixG Coeff.p s := by
    rw [state,pairG,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hm,zero_add]
  have hq : state s % wide = prefixG Coeff.m s := by
    rw [state,pairG,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
  simp only [scan,pow_zero,pack_one,add_zero,walk,stepG,hp,hq,←prefixG_succ] at hn ⊢
  split at hn
  · rename_i h
    rw [if_pos h]
    exact ⟨rfl,h⟩
  · exact (hn rfl).elim

theorem scan_succ (n s g : ℕ) :
    scan (n+1) s g =
      if scan n s g = 0 then 0 else scan n (s+2^n) (scan n s g) := by
  have h1 (i : ℕ) (_ : i < 2^n) : jump AA Coeff.p (s+i+1) < radix :=
    jump_lt _ (fun c => Nat.le_add_right _ _) _
  have h2 (i : ℕ) (_ : i < 2^n) : jump AA Coeff.m (s+i+1) < radix :=
    jump_lt _ (fun c => Nat.le_add_left _ _) _
  have h3 (i : ℕ) (_ : i < 2^n) : cutNat Cut.p (s+i+1) < radix :=
    cutNat_lt _ TT_parts.1 _
  have h4 (i : ℕ) (_ : i < 2^n) : cutNat Cut.m (s+i+1) < radix :=
    cutNat_lt _ TT_parts.2 _
  unfold scan
  rw [show (2:ℕ)^(n+1)=2^n+2^n by rw [pow_succ,mul_two],walk]
  simp only [hold_eq,pack_and _ _ h1,pack_and _ _ h2,pack_and _ _ h3,pack_and _ _ h4,
    pack_shr _ _ h1,pack_shr _ _ h2,pack_shr _ _ h3,pack_shr _ _ h4,←add_assoc]

theorem scan_spec (n s : ℕ) (hs : s+2^n ≤ 51200) (hn : scan n s (state s) ≠ 0) :
    scan n s (state s) = state (s+2^n) ∧ ∀ k : ℕ, s < k → k ≤ s+2^n → Good k := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero]
    obtain ⟨he,hg⟩ := scan_zero s (by omega) hn
    exact ⟨he, fun k hk hsk => (show k=s+1 by omega).symm ▸ hg⟩
  | succ n ih =>
    rw [scan_succ] at hn ⊢
    rw [pow_succ,mul_two] at hs ⊢
    split at hn
    · contradiction
    · rename_i hne
      rw [if_neg hne]
      obtain ⟨hl,gl⟩ := ih s ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans hs) hne
      rw [hl] at hn ⊢
      obtain ⟨hr,gr⟩ := ih (s+2^n) (by omega) hn
      rw [hr,add_assoc s]
      refine ⟨rfl, ?_⟩
      intro k hk he
      by_cases h : k ≤ s+2^n
      · exact gl k hk h
      · exact gr k (by omega) (by omega)

def Reached (s a b : ℕ) : Prop :=
  state s = pairG a b ∧ ∀ k : ℕ, 1 ≤ k → k ≤ s → Good k

theorem initial : Reached 0 0 0 := by
  refine ⟨?_,fun k hk hz => by omega⟩
  simp [state,prefixG]

theorem advance {n s a b c d : ℕ} (h : Reached s a b)
    (hv : verify n s a b AA TT = pairG c d) (hs : s+2^n ≤ 51200)
    (hp : pairG c d ≠ 0) : Reached (s+2^n) c d := by
  rw [verify_eq,←h.1] at hv
  obtain ⟨he,hg⟩ := scan_spec n s hs (hv ▸ hp)
  refine ⟨he.symm.trans hv, ?_⟩
  intro k hk hsk
  by_cases hb : k ≤ s
  · exact h.2 k hk hb
  · exact hg k (by omega) hsk
end Mert

namespace Mert
open Finset

noncomputable def hsum (A : List Coeff) (v : Coeff → ℕ) (k : ℕ) : ℝ :=
  (A.map fun c => (v c:ℝ) * H ((k:ℝ) / c.d)).sum

theorem hsucc (k d : ℕ) :
    H (↑(k+1 : ℕ) / d) = H ((k:ℝ) / d) +
      (if d ∣ k+1 then (d:ℝ) / ↑(k+1 : ℕ) else 0) := by
  simp only [H,Nat.floor_div_natCast,Nat.floor_natCast]
  by_cases hv : d ∣ k+1
  · rw [if_pos hv,Nat.succ_div_of_dvd hv,sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le _))]
    congr 1
    have hk : (0:ℝ) < ↑(k+1:ℕ) := by positivity
    have hm : (0:ℝ) < ↑(k/d+1:ℕ) := by positivity
    rw [div_eq_div_iff hm.ne' hk.ne',one_mul]
    exact_mod_cast (show k+1 = d * (k/d+1) by
      rw [←Nat.succ_div_of_dvd hv,Nat.mul_div_cancel' hv])
  · rw [if_neg hv,Nat.succ_div_of_not_dvd hv,add_zero]

theorem hsum_succ (A : List Coeff) (v : Coeff → ℕ) (k : ℕ) :
    hsum A v (k+1) = hsum A v k + (jump A v (k+1):ℝ) / ↑(k+1:ℕ) := by
  induction A with
  | nil => simp [hsum,jump]
  | cons c A ih =>
    unfold hsum jump at *
    simp only [List.map_cons,List.sum_cons,ih,hsucc k c.d]
    split <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero] <;> ring

theorem natDivIneq (u n : ℕ) (hn : 0 < n) :
    (↑(u/n):ℝ) ≤ (u:ℝ)/n ∧ (u:ℝ)/n ≤ (↑(u/n):ℝ) + 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn',div_le_iff₀ hn']
  constructor
  · exact_mod_cast Nat.div_mul_le_self u n
  · have hh : u ≤ (u/n+1)*n := by
      rw [add_mul,one_mul,mul_comm (u/n)]
      have := Nat.mod_lt u hn
      have := Nat.div_add_mod u n
      omega
    exact_mod_cast hh

theorem hsum_bounds (v : Coeff → ℕ) (k : ℕ) :
    (prefixG v k:ℝ) ≤ hsum AA v k ∧ hsum AA v k ≤ (prefixG v k:ℝ) + k := by
  induction k with
  | zero =>
    have h0 (A : List Coeff) : hsum A v 0 = 0 := by
      simp [hsum,H]
    simp [prefixG,h0]
  | succ k ih =>
    rw [prefixG_succ,hsum_succ,Nat.cast_add]
    obtain ⟨hl,hu⟩ := natDivIneq (jump AA v (k+1)) (k+1) (by omega)
    refine ⟨add_le_add ih.1 hl, ?_⟩
    refine (add_le_add ih.2 hu).trans_eq ?_
    rw [Nat.cast_add,Nat.cast_one]
    ring

theorem G_floor (x : ℝ) :
    G x = (hsum AA Coeff.p ⌊x⌋₊ - hsum AA Coeff.m ⌊x⌋₊) / 10000000000000 := by
  suffices hh : ∀ A : List Coeff, (A.map fun c => c.b * H (x / c.d)).sum =
      (hsum A Coeff.p ⌊x⌋₊ - hsum A Coeff.m ⌊x⌋₊) / 10000000000000 from hh AA
  intro A
  induction A with
  | nil => simp [hsum]
  | cons c A ih =>
    have he : H (x/c.d) = H ((⌊x⌋₊:ℝ)/c.d) := by
      simp only [H,Nat.floor_div_natCast,Nat.floor_natCast]
    unfold hsum at *
    simp only [List.map_cons,List.sum_cons,ih,he]
    rw [Coeff.b]
    ring
end Mert

namespace Mert

theorem upper_from_natural {x y : ℝ} (hx : 0 ≤ x) {k e : ℕ} (ht : x ≤ (k:ℝ)+1)
    (hy : ((k:ℝ)+1) * y ≤ e) : x * (y / 10000000000000) ≤ (e:ℝ) / 10000000000000 := by
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  by_cases h : 0 ≤ y
  · exact (mul_le_mul_of_nonneg_right ht h).trans hy
  · exact (mul_nonpos_of_nonneg_of_nonpos hx (not_le.mp h).le).trans (Nat.cast_nonneg _)

theorem real_from_check {x c p m : ℝ} (hx : 0 ≤ x)
    (hl : 0.999999999 ≤ c) (hu : c ≤ 1.000000001)
    {k gp gm ep em : ℕ} (ht : x ≤ (k:ℝ)+1)
    (hp : (gp:ℝ) ≤ p ∧ p ≤ (gp:ℝ) + k)
    (hm : (gm:ℝ) ≤ m ∧ m ≤ (gm:ℝ) + k)
    (hn : (k+1)*(10000000010000 + gm + k) ≤ (k+1)*gp + ep ∧
          (k+1)*(gp + k) ≤ (k+1)*(9999999990000 + gm) + em) :
    x * (c - (p-m)/10000000000000) ≤ (ep:ℝ)/10000000000000 ∧
    x * ((p-m)/10000000000000 - c) ≤ (em:ℝ)/10000000000000 := by
  have hn1 : ((k:ℝ)+1)*(10000000010000 + gm + k) ≤ ((k:ℝ)+1)*gp + ep := by
    exact_mod_cast hn.1
  have hn2 : ((k:ℝ)+1)*(gp + k) ≤ ((k:ℝ)+1)*(9999999990000 + gm) + em := by
    exact_mod_cast hn.2
  constructor
  · rw [show c - (p-m)/10000000000000 = (10000000000000*c + m - p)/10000000000000 by ring]
    apply upper_from_natural hx ht
    calc
      _ ≤ ((k:ℝ)+1)*(10000000010000 + gm + k - gp) :=
        mul_le_mul_of_nonneg_left (by linarith only [hu,hp.1,hm.2]) (by positivity)
      _ ≤ _ := by linarith only [hn1]
  · rw [show (p-m)/10000000000000-c = (p-(10000000000000*c+m))/10000000000000 by ring]
    apply upper_from_natural hx ht
    calc
      _ ≤ ((k:ℝ)+1)*(gp + k - (9999999990000 + gm)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hl,hp.2,hm.1]) (by positivity)
      _ ≤ _ := by linarith only [hn2]

theorem envelope_of_checked (hc : ∀ k : ℕ, 1 ≤ k → k ≤ 50000 → Good k)
    (hl : 0.999999999 ≤ C) (hu : C ≤ 1.000000001) {x : ℝ}
    (hx : 1 ≤ x) (hk : x < 50001) :
    x * (C - G x) ≤ E Cut.p x ∧ x * (G x - C) ≤ E Cut.m x := by
  have hx0 : 0 ≤ x := by linarith
  have hk1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hk2 : ⌊x⌋₊ ≤ 50000 := by
    have hh : ⌊x⌋₊ < 50001 := (Nat.floor_lt hx0).mpr (by norm_cast)
    omega
  rw [G_floor,E_eq _ hx0,E_eq _ hx0]
  exact real_from_check hx0 hl hu (Nat.lt_floor_add_one x).le
    (hsum_bounds Coeff.p _) (hsum_bounds Coeff.m _) (hc _ hk1 hk2)
end Mert

namespace Mert
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify0 : verify 11 0 0 0 AA TT = pairG 136104040021688 126107435712250 := by exact of_decide_eq_true rfl
theorem slab0 : Reached 2048 136104040021688 126107435712250 :=
  @advance 11 0 0 0 136104040021688 126107435712250 initial verify0 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify1 : verify 11 2048 136104040021688 126107435712250 AA TT = pairG 151067094342389 141060085364188 := by exact of_decide_eq_true rfl
theorem slab1 : Reached 4096 151067094342389 141060085364188 :=
  @advance 11 2048 136104040021688 126107435712250 151067094342389 141060085364188 slab0 verify1 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify2 : verify 11 4096 151067094342389 141060085364188 AA TT = pairG 159801038712812 149804959097474 := by exact of_decide_eq_true rfl
theorem slab2 : Reached 6144 159801038712812 149804959097474 :=
  @advance 11 4096 151067094342389 141060085364188 159801038712812 149804959097474 slab1 verify2 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify3 : verify 11 6144 159801038712812 149804959097474 AA TT = pairG 166016029506127 156016627232760 := by exact of_decide_eq_true rfl
theorem slab3 : Reached 8192 166016029506127 156016627232760 :=
  @advance 11 6144 159801038712812 149804959097474 166016029506127 156016627232760 slab2 verify3 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify4 : verify 11 8192 166016029506127 156016627232760 AA TT = pairG 170822496884507 160825178381700 := by exact of_decide_eq_true rfl
theorem slab4 : Reached 10240 170822496884507 160825178381700 :=
  @advance 11 8192 166016029506127 156016627232760 170822496884507 160825178381700 slab3 verify4 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify5 : verify 11 10240 170822496884507 160825178381700 AA TT = pairG 174759819724036 164760656113108 := by exact of_decide_eq_true rfl
theorem slab5 : Reached 12288 174759819724036 164760656113108 :=
  @advance 11 10240 170822496884507 160825178381700 174759819724036 164760656113108 slab4 verify5 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify6 : verify 11 12288 174759819724036 164760656113108 AA TT = pairG 178082702002628 168082217474454 := by exact of_decide_eq_true rfl
theorem slab6 : Reached 14336 178082702002628 168082217474454 :=
  @advance 11 12288 174759819724036 164760656113108 178082702002628 168082217474454 slab5 verify6 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify7 : verify 11 14336 178082702002628 168082217474454 AA TT = pairG 180966982031568 170967585364058 := by exact of_decide_eq_true rfl
theorem slab7 : Reached 16384 180966982031568 170967585364058 :=
  @advance 11 14336 178082702002628 168082217474454 180966982031568 170967585364058 slab6 verify7 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify8 : verify 11 16384 180966982031568 170967585364058 AA TT = pairG 183507719619256 173508018163534 := by exact of_decide_eq_true rfl
theorem slab8 : Reached 18432 183507719619256 173508018163534 :=
  @advance 11 16384 180966982031568 170967585364058 183507719619256 173508018163534 slab7 verify8 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify9 : verify 11 18432 183507719619256 173508018163534 AA TT = pairG 185780215054172 175780265602643 := by exact of_decide_eq_true rfl
theorem slab9 : Reached 20480 185780215054172 175780265602643 :=
  @advance 11 18432 183507719619256 173508018163534 185780215054172 175780265602643 slab8 verify9 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify10 : verify 11 20480 185780215054172 175780265602643 AA TT = pairG 187834817328623 177836745975596 := by exact of_decide_eq_true rfl
theorem slab10 : Reached 22528 187834817328623 177836745975596 :=
  @advance 11 20480 185780215054172 175780265602643 187834817328623 177836745975596 slab9 verify10 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify11 : verify 11 22528 187834817328623 177836745975596 AA TT = pairG 189716341191508 179715653684482 := by exact of_decide_eq_true rfl
theorem slab11 : Reached 24576 189716341191508 179715653684482 :=
  @advance 11 22528 187834817328623 177836745975596 189716341191508 179715653684482 slab10 verify11 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify12 : verify 11 24576 189716341191508 179715653684482 AA TT = pairG 191441710493024 181442640406607 := by exact of_decide_eq_true rfl
theorem slab12 : Reached 26624 191441710493024 181442640406607 :=
  @advance 11 24576 189716341191508 179715653684482 191441710493024 181442640406607 slab11 verify12 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify13 : verify 11 26624 191441710493024 181442640406607 AA TT = pairG 193041461367364 183039169652955 := by exact of_decide_eq_true rfl
theorem slab13 : Reached 28672 193041461367364 183039169652955 :=
  @advance 11 26624 191441710493024 181442640406607 193041461367364 183039169652955 slab12 verify13 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify14 : verify 11 28672 193041461367364 183039169652955 AA TT = pairG 194528688010403 184528959359878 := by exact of_decide_eq_true rfl
theorem slab14 : Reached 30720 194528688010403 184528959359878 :=
  @advance 11 28672 193041461367364 183039169652955 194528688010403 184528959359878 slab13 verify14 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify15 : verify 11 30720 194528688010403 184528959359878 AA TT = pairG 195921327873780 185922383435303 := by exact of_decide_eq_true rfl
theorem slab15 : Reached 32768 195921327873780 185922383435303 :=
  @advance 11 30720 194528688010403 184528959359878 195921327873780 185922383435303 slab14 verify15 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify16 : verify 11 32768 195921327873780 185922383435303 AA TT = pairG 197230044513904 187230670350723 := by exact of_decide_eq_true rfl
theorem slab16 : Reached 34816 197230044513904 187230670350723 :=
  @advance 11 32768 195921327873780 185922383435303 197230044513904 187230670350723 slab15 verify16 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify17 : verify 11 34816 197230044513904 187230670350723 AA TT = pairG 198464238817474 188464488318526 := by exact of_decide_eq_true rfl
theorem slab17 : Reached 36864 198464238817474 188464488318526 :=
  @advance 11 34816 197230044513904 187230670350723 198464238817474 188464488318526 slab16 verify17 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify18 : verify 11 36864 198464238817474 188464488318526 AA TT = pairG 199628641737282 189628662971184 := by exact of_decide_eq_true rfl
theorem slab18 : Reached 38912 199628641737282 189628662971184 :=
  @advance 11 36864 198464238817474 188464488318526 199628641737282 189628662971184 slab17 verify18 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify19 : verify 11 38912 199628641737282 189628662971184 AA TT = pairG 200736490166404 190737174949984 := by exact of_decide_eq_true rfl
theorem slab19 : Reached 40960 200736490166404 190737174949984 :=
  @advance 11 38912 199628641737282 189628662971184 200736490166404 190737174949984 slab18 verify19 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify20 : verify 11 40960 200736490166404 190737174949984 AA TT = pairG 201788571464517 191788798669367 := by exact of_decide_eq_true rfl
theorem slab20 : Reached 43008 201788571464517 191788798669367 :=
  @advance 11 40960 200736490166404 190737174949984 201788571464517 191788798669367 slab19 verify20 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify21 : verify 11 43008 201788571464517 191788798669367 AA TT = pairG 202793412314248 192793097399843 := by exact of_decide_eq_true rfl
theorem slab21 : Reached 45056 202793412314248 192793097399843 :=
  @advance 11 43008 201788571464517 191788798669367 202793412314248 192793097399843 slab20 verify21 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify22 : verify 11 45056 202793412314248 192793097399843 AA TT = pairG 203753152971369 193752984902860 := by exact of_decide_eq_true rfl
theorem slab22 : Reached 47104 203753152971369 193752984902860 :=
  @advance 11 45056 202793412314248 192793097399843 203753152971369 193752984902860 slab21 verify22 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify23 : verify 11 47104 203753152971369 193752984902860 AA TT = pairG 204671073440362 194671193887786 := by exact of_decide_eq_true rfl
theorem slab23 : Reached 49152 204671073440362 194671193887786 :=
  @advance 11 47104 203753152971369 193752984902860 204671073440362 194671193887786 slab22 verify23 (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verify24 : verify 11 49152 204671073440362 194671193887786 AA TT = pairG 205551821916142 195552106636228 := by exact of_decide_eq_true rfl
theorem slab24 : Reached 51200 205551821916142 195552106636228 :=
  @advance 11 49152 204671073440362 194671193887786 205551821916142 195552106636228 slab23 verify24 (by decide) (by decide)

theorem checked (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ 50000) : Good k :=
  slab24.2 k hk (hle.trans (by decide))
end Mert

namespace Mert
theorem envelope (hl : 0.999999999 ≤ C) (hu : C ≤ 1.000000001) {x : ℝ}
    (hx : 1 ≤ x) (hk : x < 50001) :
    x * (C - G x) ≤ E Cut.p x ∧ x * (G x - C) ≤ E Cut.m x :=
  envelope_of_checked checked hl hu hx hk
end Mert

theorem OMA.solution : OMA.R_oeis_a047802_R1_H2_R1.H2 := by
  have he := Mert.constants
  have hm := Mert.main_bound he (Mert.envelope he.1.1 he.1.2)
  exact Mert.products _ (Mert.shift_to_primes hm MWindow.window MWindow.offset)
