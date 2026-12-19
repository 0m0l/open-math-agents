import OMAReductions.R_oeis_a329733_R1_H1_R1
import Mathlib

open Real Chebyshev ArithmeticFunction Finset

/-- log n! as a von Mangoldt sum. -/
theorem a329733h3_logfact (N : ℕ) : ∀ n, n ≤ N →
    Real.log (n.factorial : ℝ) = ∑ d ∈ range (N + 1), Λ d * ((n / d : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih (by omega)]
    have hdiv : ∑ d ∈ range (N + 1), (if d ∣ n + 1 then Λ d else 0) = Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_filter, ← vonMangoldt_sum]
      congr 1
      ext d
      simp only [mem_filter, mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩; exact ⟨by have := Nat.le_of_dvd (by omega) h; omega, h⟩
    rw [← hdiv, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split_ifs <;> push_cast <;> ring

/-- The Chebyshev weight. -/
theorem a329733h3_weight (t : ℕ) :
    t / 2 + t / 3 + t / 5 ≤ t + t / 30 ∧ t + t / 30 ≤ t / 2 + t / 3 + t / 5 + 1 ∧
      (1 ≤ t → t ≤ 5 → t + t / 30 = t / 2 + t / 3 + t / 5 + 1) := by
  refine ⟨by omega, by omega, fun h1 h2 => by interval_cases t <;> rfl⟩

noncomputable def a329733h3_C (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - Real.log ((n / 2).factorial : ℝ) - Real.log ((n / 3).factorial : ℝ)
    - Real.log ((n / 5).factorial : ℝ) + Real.log ((n / 30).factorial : ℝ)

theorem a329733h3_psi_nat (n : ℕ) : ψ (n : ℝ) = ∑ d ∈ range (n + 1), Λ d := by
  rw [psi, Nat.floor_natCast, Finset.range_eq_Ico]
  have : Ico 0 (n + 1) = insert 0 (Ioc 0 n) := by
    ext d; simp only [mem_Ico, mem_insert, mem_Ioc]; omega
  rw [this, Finset.sum_insert (by simp)]
  simp

theorem a329733h3_C_sum (n : ℕ) : a329733h3_C n = ∑ d ∈ range (n + 1),
    Λ d * (((n / d : ℕ) : ℝ) - ((n / d / 2 : ℕ) : ℝ) - ((n / d / 3 : ℕ) : ℝ) - ((n / d / 5 : ℕ) : ℝ)
      + ((n / d / 30 : ℕ) : ℝ)) := by
  unfold a329733h3_C
  rw [a329733h3_logfact n n le_rfl, a329733h3_logfact n (n / 2) (Nat.div_le_self _ _),
    a329733h3_logfact n (n / 3) (Nat.div_le_self _ _), a329733h3_logfact n (n / 5) (Nat.div_le_self _ _),
    a329733h3_logfact n (n / 30) (Nat.div_le_self _ _)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : ∀ k, n / k / d = n / d / k := fun k => by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [e 2, e 3, e 5, e 30]
  ring

theorem a329733h3_C_le_psi (n : ℕ) : a329733h3_C n ≤ ψ (n : ℝ) := by
  rw [a329733h3_C_sum, a329733h3_psi_nat]
  refine Finset.sum_le_sum fun d _ => ?_
  have w := (a329733h3_weight (n / d)).2.1
  have w' : (((n / d : ℕ) : ℝ) - ((n / d / 2 : ℕ) : ℝ) - ((n / d / 3 : ℕ) : ℝ) - ((n / d / 5 : ℕ) : ℝ)
      + ((n / d / 30 : ℕ) : ℝ)) ≤ 1 := by
    have : ((n / d + n / d / 30 : ℕ) : ℝ) ≤ ((n / d / 2 + n / d / 3 + n / d / 5 + 1 : ℕ) : ℝ) :=
      by exact_mod_cast w
    push_cast at this; linarith
  calc Λ d * _ ≤ Λ d * 1 := mul_le_mul_of_nonneg_left w' vonMangoldt_nonneg
    _ = Λ d := mul_one _

theorem a329733h3_psi_le_C (n : ℕ) : ψ (n : ℝ) - ψ ((n / 6 : ℕ) : ℝ) ≤ a329733h3_C n := by
  rw [a329733h3_C_sum, a329733h3_psi_nat, a329733h3_psi_nat]
  have hsplit : ∑ d ∈ range (n / 6 + 1), Λ d =
      ∑ d ∈ range (n + 1), (if d ≤ n / 6 then Λ d else 0) := by
    rw [← Finset.sum_filter]
    congr 1
    ext d; simp only [mem_filter, mem_range]; omega
  rw [hsplit, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdn : d ≤ n := by simp at hd; omega
  have w := a329733h3_weight (n / d)
  have g0 : (0 : ℝ) ≤ (((n / d : ℕ) : ℝ) - ((n / d / 2 : ℕ) : ℝ) - ((n / d / 3 : ℕ) : ℝ)
      - ((n / d / 5 : ℕ) : ℝ) + ((n / d / 30 : ℕ) : ℝ)) := by
    have : ((n / d / 2 + n / d / 3 + n / d / 5 : ℕ) : ℝ) ≤ ((n / d + n / d / 30 : ℕ) : ℝ) :=
      by exact_mod_cast w.1
    push_cast at this; linarith
  split_ifs with h
  · simp only [sub_self]
    exact mul_nonneg vonMangoldt_nonneg g0
  · rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp
    have h1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le h0).mpr (by omega)
    have h5 : n / d ≤ 5 := by
      rw [Nat.div_le_iff_le_mul_add_pred h0]; omega
    have := w.2.2 h1 h5
    have e : (((n / d : ℕ) : ℝ) - ((n / d / 2 : ℕ) : ℝ) - ((n / d / 3 : ℕ) : ℝ)
      - ((n / d / 5 : ℕ) : ℝ) + ((n / d / 30 : ℕ) : ℝ)) = 1 := by
      have : ((n / d + n / d / 30 : ℕ) : ℝ) = ((n / d / 2 + n / d / 3 + n / d / 5 + 1 : ℕ) : ℝ) :=
        by exact_mod_cast this
      push_cast at this; linarith
    rw [e]; simp

theorem a329733h3_T_lo (k : ℕ) : (k : ℝ) * Real.log k - k ≤ Real.log (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have hpos : 0 < (k : ℝ) ^ k / (k.factorial : ℝ) := by positivity
  have := (Real.log_le_iff_le_exp hpos).mpr h
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at this
  linarith

theorem a329733h3_T_hi (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log k - k + Real.log k / 2 + 1 := by
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (k - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Nat.sub_add_cancel hk] at hanti
  rw [Stirling.stirlingSeq_one] at hanti
  unfold Stirling.stirlingSeq at hanti
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : √(2 * (k : ℝ)) = √2 * √k := by rw [Real.sqrt_mul (by norm_num)]
  have hden : 0 < √(2 * (k : ℝ)) * ((k : ℝ) / rexp 1) ^ k := by positivity
  rw [div_le_iff₀ hden, h2] at hanti
  have hs2 : 0 < √(2 : ℝ) := by positivity
  have e : rexp 1 / √2 * (√2 * √(k : ℝ) * ((k : ℝ) / rexp 1) ^ k)
      = rexp 1 * √(k : ℝ) * ((k : ℝ) / rexp 1) ^ k := by field_simp
  rw [e] at hanti
  have hl := Real.log_le_log (by positivity) hanti
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_sqrt hk'.le, Real.log_pow, Real.log_div hk'.ne' (by positivity),
    Real.log_exp] at hl
  linarith

/-- f(x) - f(y) ≤ (x-y) log x for f(x) = x log x - x. -/
theorem a329733h3_f1 {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    (x * Real.log x - x) - (y * Real.log y - y) ≤ (x - y) * Real.log x := by
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have : y * (Real.log x - Real.log y) ≤ y * (x / y - 1) := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub, div_sub_one hy.ne', mul_div_cancel₀ _ hy.ne'] at this
  nlinarith

theorem a329733h3_f2 {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    (x - y) * Real.log y ≤ (x * Real.log x - x) - (y * Real.log y - y) := by
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', inv_div] at h
  have : x * (1 - y / x) ≤ x * (Real.log x - Real.log y) := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hx.ne'] at this
  nlinarith

/-- the floor quotient sits within 1 of the real quotient -/
theorem a329733h3_divcast (n k : ℕ) (hk : 0 < k) :
    ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k ∧ (n : ℝ) / k - 1 < ((n / k : ℕ) : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e := Nat.div_add_mod n k
  have hm := Nat.mod_lt n hk
  have e' : (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) = n := by exact_mod_cast e
  have hm' : ((n % k : ℕ) : ℝ) < k := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ ((n % k : ℕ) : ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ hk']; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hk']; nlinarith

/-- the floor factorial versus the smooth main term -/
theorem a329733h3_Tq (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ((n : ℝ) / k * Real.log ((n : ℝ) / k) - (n : ℝ) / k) - Real.log n
      ≤ Real.log ((n / k).factorial : ℝ) ∧
    Real.log ((n / k).factorial : ℝ) ≤
      ((n : ℝ) / k * Real.log ((n : ℝ) / k) - (n : ℝ) / k) + Real.log n / 2 + 1 := by
  obtain ⟨h1, h2⟩ := a329733h3_divcast n k hk
  have hq : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hq' : (1 : ℝ) ≤ ((n / k : ℕ) : ℝ) := by exact_mod_cast hq
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans hk hkn)
  have hr1 : 1 ≤ (n : ℝ) / k := le_trans hq' h1
  have hrn : (n : ℝ) / k ≤ n := div_le_self (by linarith) (by exact_mod_cast hk)
  have hlogr : Real.log ((n : ℝ) / k) ≤ Real.log n := Real.log_le_log (by linarith) hrn
  have hlogr0 : 0 ≤ Real.log ((n : ℝ) / k) := Real.log_nonneg hr1
  have hlogq : Real.log ((n / k : ℕ) : ℝ) ≤ Real.log n := Real.log_le_log (by linarith) (le_trans h1 hrn)
  have hlogq0 : 0 ≤ Real.log ((n / k : ℕ) : ℝ) := Real.log_nonneg hq'
  have f1 := a329733h3_f1 (by linarith) h1
  have f2 := a329733h3_f2 (by linarith) h1
  have lo := a329733h3_T_lo (n / k)
  have hi := a329733h3_T_hi (n / k) hq
  constructor
  · have : ((n : ℝ) / k - ((n / k : ℕ) : ℝ)) * Real.log ((n : ℝ) / k) ≤ Real.log ((n : ℝ) / k) := by
      nlinarith
    linarith
  · have : 0 ≤ ((n : ℝ) / k - ((n / k : ℕ) : ℝ)) * Real.log ((n / k : ℕ) : ℝ) := by
      apply mul_nonneg <;> linarith
    linarith

noncomputable def a329733h3_A : ℝ := (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30

theorem a329733h3_A_bounds : (0.92115 : ℝ) ≤ a329733h3_A ∧ a329733h3_A ≤ 0.92145 := by
  have eK : 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5
      = 40 * Real.log 2 + Real.log ((1007769600000 : ℝ) / 1099511627776) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have a : (1007769600000 : ℝ) = 2 ^ 14 * 3 ^ 9 * 5 ^ 5 := by norm_num
    have b : (1099511627776 : ℝ) = 2 ^ 40 := by norm_num
    rw [a, b, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have l1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (1007769600000 : ℝ) / 1099511627776 by norm_num)
  have l2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1007769600000 : ℝ) / 1099511627776 by norm_num)
  have t1 := Real.log_two_gt_d9
  have t2 := Real.log_two_lt_d9
  unfold a329733h3_A
  rw [eK]
  norm_num at l1 l2 t1 t2 ⊢
  constructor <;> linarith

theorem a329733h3_main_term (n : ℝ) (hn : 0 < n) :
    (n * Real.log n - n) - (n / 2 * Real.log (n / 2) - n / 2) - (n / 3 * Real.log (n / 3) - n / 3)
      - (n / 5 * Real.log (n / 5) - n / 5) + (n / 30 * Real.log (n / 30) - n / 30)
      = a329733h3_A * n := by
  unfold a329733h3_A
  have e30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.log_div hn.ne' (by norm_num), Real.log_div hn.ne' (by norm_num),
    Real.log_div hn.ne' (by norm_num), Real.log_div hn.ne' (by norm_num), e30]
  ring

theorem a329733h3_C_bounds (n : ℕ) (hn : 30 ≤ n) :
    a329733h3_A * n - 5 / 2 * Real.log n - 3 ≤ a329733h3_C n ∧
      a329733h3_C n ≤ a329733h3_A * n + 4 * Real.log n + 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have m := a329733h3_main_term n hn'
  have t2 := a329733h3_Tq n 2 (by norm_num) (by omega)
  have t3 := a329733h3_Tq n 3 (by norm_num) (by omega)
  have t5 := a329733h3_Tq n 5 (by norm_num) (by omega)
  have t30 := a329733h3_Tq n 30 (by norm_num) hn
  have lo := a329733h3_T_lo n
  have hi := a329733h3_T_hi n (by omega)
  push_cast at t2 t3 t5 t30
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  unfold a329733h3_C
  constructor <;> linarith

/-! ## Chebyshev upper bound psi x ≤ 1.11 x -/

def a329733h3_lc (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih i L =>
      Bool.and (Nat.blt (Nat.div (Nat.mul L (Nat.succ i)) (Nat.gcd L (Nat.succ i)))
          (Nat.pow 2 (Nat.div (Nat.mul 8 (Nat.succ i)) 5)))
        (ih (Nat.succ i) (Nat.div (Nat.mul L (Nat.succ i)) (Nat.gcd L (Nat.succ i))))) fuel

theorem a329733h3_lcmUpto_succ (i : ℕ) : Nat.lcmUpto (i + 1) = Nat.lcm (Nat.lcmUpto i) (i + 1) := by
  unfold Nat.lcmUpto
  rw [show Icc 1 (i + 1) = insert (i + 1) (Icc 1 i) by
    ext x; simp only [mem_Icc, mem_insert]; omega, Finset.lcm_insert]
  simp only [id]
  exact Nat.lcm_comm _ _

theorem a329733h3_lc_sound : ∀ fuel i, a329733h3_lc fuel i (Nat.lcmUpto i) = true →
    ∀ j, i < j → j ≤ i + fuel → Nat.lcmUpto j < 2 ^ (8 * j / 5) := by
  intro fuel
  induction fuel with
  | zero => intro i _ j h1 h2; omega
  | succ f ih =>
    intro i h j h1 h2
    have h' : (Bool.and (Nat.blt (Nat.lcm (Nat.lcmUpto i) (i + 1)) (2 ^ (8 * (i + 1) / 5)))
        (a329733h3_lc f (i + 1) (Nat.lcm (Nat.lcmUpto i) (i + 1)))) = true := h
    rw [← a329733h3_lcmUpto_succ, Bool.and_eq_true, Nat.blt_eq] at h'
    rcases Nat.lt_or_ge (i + 1) j with hj | hj
    · exact ih (i + 1) h'.2 j hj (by omega)
    · rw [show j = i + 1 by omega]; exact h'.1

theorem a329733h3_lc_run : a329733h3_lc 20000 0 1 = true := by decide +kernel

theorem a329733h3_psi_small (n : ℕ) (hn : n ≤ 20000) : ψ (n : ℝ) ≤ 1.11 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [psi_zero]
  have h := a329733h3_lc_sound 20000 0 (by simpa [Nat.lcmUpto] using a329733h3_lc_run) n hpos (by omega)
  rw [psi_eq_log_lcmUpto]
  have h' : ((Nat.lcmUpto n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (8 * n / 5) := by exact_mod_cast h.le
  have hl := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) h'
  rw [Real.log_pow] at hl
  have hq : ((8 * n / 5 : ℕ) : ℝ) ≤ 8 * n / 5 := by
    have := (a329733h3_divcast (8 * n) 5 (by norm_num)).1
    push_cast at this; linarith
  have t2 := Real.log_two_lt_d9
  have l0 : 0 ≤ Real.log 2 := by positivity
  have : ((8 * n / 5 : ℕ) : ℝ) * Real.log 2 ≤ (8 * n / 5) * 0.6931471808 := by
    apply mul_le_mul hq (by linarith) l0 (by positivity)
  nlinarith

theorem a329733h3_log_lin (x : ℝ) (hx : 0 < x) : Real.log x ≤ 6.6247 + x / 2048 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 2048 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  have e : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]; norm_num
  have t2 := Real.log_two_lt_d9
  rw [e] at h
  norm_num at t2
  linarith

theorem a329733h3_psi_nat_le : ∀ n : ℕ, ψ (n : ℝ) ≤ 1.11 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 20000 n with hn | hn
    · have hC := a329733h3_psi_le_C n
      have hb := (a329733h3_C_bounds n (by omega)).2
      have hA := a329733h3_A_bounds.2
      have h6 := ih (n / 6) (by omega)
      have hq := (a329733h3_divcast n 6 (by norm_num)).1
      have hn' : (20000 : ℝ) < n := by exact_mod_cast hn
      have hlog := a329733h3_log_lin n (by linarith)
      push_cast at hq
      nlinarith
    · exact a329733h3_psi_small n hn

theorem a329733h3_psi_le (x : ℝ) (hx : 0 ≤ x) : ψ x ≤ 1.11 * x := by
  rw [psi_eq_psi_coe_floor]
  have := a329733h3_psi_nat_le ⌊x⌋₊
  have := Nat.floor_le hx
  nlinarith

theorem a329733h3_theta_le (x : ℝ) (hx : 0 ≤ x) : θ x ≤ 1.11 * x :=
  le_trans (theta_le_psi x) (a329733h3_psi_le x hx)

/-! ## Chebyshev lower bound for theta -/

theorem a329733h3_theta_lo (m : ℕ) (hm : 30 ≤ m) :
    0.92115 * (m : ℝ) - 8.33 * √(m : ℝ) - 3 ≤ θ (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hd := psi_sub_theta_le_psi_add_psi_add_psi (m : ℝ)
  have r2 : (m : ℝ) ^ ((2 : ℝ)⁻¹) = √(m : ℝ) := by rw [Real.sqrt_eq_rpow]; norm_num
  have r3 : (m : ℝ) ^ ((3 : ℝ)⁻¹) ≤ √(m : ℝ) := by
    rw [← r2]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have r5 : (m : ℝ) ^ ((5 : ℝ)⁻¹) ≤ √(m : ℝ) := by
    rw [← r2]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have p2 := a329733h3_psi_le ((m : ℝ) ^ ((2 : ℝ)⁻¹)) (by positivity)
  have p3 := a329733h3_psi_le ((m : ℝ) ^ ((3 : ℝ)⁻¹)) (by positivity)
  have p5 := a329733h3_psi_le ((m : ℝ) ^ ((5 : ℝ)⁻¹)) (by positivity)
  rw [r2] at p2 hd
  have hC := a329733h3_C_le_psi m
  have hb := (a329733h3_C_bounds m hm).1
  have hA := a329733h3_A_bounds.1
  have hAm : 0.92115 * (m : ℝ) ≤ a329733h3_A * m := mul_le_mul_of_nonneg_right hA (by positivity)
  have hs : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
  have hlog : Real.log (m : ℝ) ≤ 2 * √(m : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < √(m : ℝ) by positivity)
    rw [Real.log_sqrt (by positivity)] at h1
    linarith
  linarith

/-! ## primes in an interval, and counting -/

theorem a329733h3_prime_between (y m : ℝ) (h : θ y < θ m) : ∃ p : ℕ, p.Prime ∧ y < p ∧ (p : ℝ) ≤ m := by
  by_contra hno
  push Not at hno
  apply absurd h
  rw [not_lt, theta, theta]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [mem_filter, mem_Ioc] at hp ⊢
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.1
    have hpm : (p : ℝ) ≤ m := by
      have := Nat.floor_le (show 0 ≤ m by
        have : (p : ℝ) ≤ ⌊m⌋₊ := by exact_mod_cast hp.1.2
        have h0 : (0 : ℝ) < ⌊m⌋₊ := lt_of_lt_of_le hp0 this
        by_contra hneg; push Not at hneg
        rw [Nat.floor_of_nonpos hneg.le] at h0; simp at h0)
      exact le_trans (by exact_mod_cast hp.1.2) this
    have hpy : (p : ℝ) ≤ y := by
      by_contra hc; push Not at hc; exact absurd (hno p hp.2 hc) (not_lt.mpr hpm)
    exact ⟨⟨hp.1.1, Nat.le_floor hpy⟩, hp.2⟩
  · intro p hp _
    simp only [mem_filter] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)

theorem a329733h3_pi_step (z x : ℕ) (hz : 1 ≤ z) (hzx : z ≤ x) :
    ((Nat.primeCounting x : ℝ) - Nat.primeCounting z) * Real.log z ≤ θ (x : ℝ) - θ (z : ℝ) := by
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log, ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE z ⊆ Nat.primesLE x := Nat.primesLE_mono hzx
  rw [← Finset.sum_sdiff hsub, ← Finset.card_sdiff_add_card_eq_card hsub]
  push_cast
  ring_nf
  have : ((Nat.primesLE x \ Nat.primesLE z).card : ℝ) * Real.log z
      ≤ ∑ p ∈ Nat.primesLE x \ Nat.primesLE z, Real.log p := by
    rw [← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro p hp
    simp only [mem_sdiff, Nat.mem_primesLE] at hp
    apply Real.log_le_log (by exact_mod_cast hz)
    have : z < p := by by_contra hc; push Not at hc; exact hp.2 ⟨hc, hp.1.2⟩
    exact_mod_cast this.le
  linarith

theorem a329733h3_pi_le_self (w : ℕ) : Nat.primeCounting w ≤ w := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc (Nat.primesLE w).card ≤ (Icc 1 w).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Nat.mem_primesLE, mem_Icc] at hp ⊢
        exact ⟨hp.2.one_lt.le, hp.1⟩
    _ = w := by simp

theorem a329733h3_sqrt_le (a n : ℕ) (h : a ≤ n) : √(a : ℝ) ≤ √(n : ℝ) :=
  Real.sqrt_le_sqrt (by exact_mod_cast h)

theorem a329733h3_big (n : ℕ) (hn : 350000 ≤ n) :
    ∃ p < n, p.Prime ∧ 972 ≤ p ∧ n + 9 ≤ 2 * p - 1 - 2 * Nat.primeCounting (3 * p) := by
  have hz : 131072 ≤ 3 * n / 8 := by omega
  have hw : 4096 ≤ 3 * n / 8 / 30 := by omega
  have hnR : (350000 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by positivity)
  have hs0 : 591 ≤ √(n : ℝ) := by
    have := Real.sqrt_le_sqrt (show ((591 : ℝ)) ^ 2 ≤ n by nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsn : 591 * √(n : ℝ) ≤ n := by nlinarith
  -- casts of the floor quotients
  have zq := a329733h3_divcast (3 * n) 8 (by norm_num)
  have wq := a329733h3_divcast (3 * n / 8) 30 (by norm_num)
  push_cast at zq wq
  -- theta bounds
  have Tm := a329733h3_theta_lo (n - 1) (by omega)
  have Tz := a329733h3_theta_le ((3 * n / 8 : ℕ) : ℝ) (by positivity)
  have Tw := a329733h3_theta_lo (3 * n / 8 / 30) (by omega)
  have T3 := a329733h3_theta_le ((3 * n : ℕ) : ℝ) (by positivity)
  have sm := a329733h3_sqrt_le (n - 1) n (by omega)
  have sw := a329733h3_sqrt_le (3 * n / 8 / 30) n (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hn1] at Tm
  push_cast at T3
  -- log bounds
  have t2 := Real.log_two_gt_d9
  have Lz : (11.783 : ℝ) ≤ Real.log ((3 * n / 8 : ℕ) : ℝ) := by
    have h := Real.log_le_log (by norm_num) (show ((131072 : ℕ) : ℝ) ≤ ((3 * n / 8 : ℕ) : ℝ) by
      exact_mod_cast hz)
    rw [show ((131072 : ℕ) : ℝ) = 2 ^ 17 by norm_num, Real.log_pow] at h
    norm_num at t2 h ⊢; linarith
  have Lw : (8.317 : ℝ) ≤ Real.log ((3 * n / 8 / 30 : ℕ) : ℝ) := by
    have h := Real.log_le_log (by norm_num) (show ((4096 : ℕ) : ℝ) ≤ ((3 * n / 8 / 30 : ℕ) : ℝ) by
      exact_mod_cast hw)
    rw [show ((4096 : ℕ) : ℝ) = 2 ^ 12 by norm_num, Real.log_pow] at h
    norm_num at t2 h ⊢; linarith
  -- counting steps
  have P1 := a329733h3_pi_step (3 * n / 8) (3 * n) (by omega) (by omega)
  have P2 := a329733h3_pi_step (3 * n / 8 / 30) (3 * n / 8) (by omega) (by omega)
  have M1 : ((Nat.primeCounting (3 * n / 8) : ℕ) : ℝ) ≤ Nat.primeCounting (3 * n) := by
    exact_mod_cast Nat.monotone_primeCounting (show 3 * n / 8 ≤ 3 * n by omega)
  have M2 : ((Nat.primeCounting (3 * n / 8 / 30) : ℕ) : ℝ) ≤ Nat.primeCounting (3 * n / 8) := by
    exact_mod_cast Nat.monotone_primeCounting (show 3 * n / 8 / 30 ≤ 3 * n / 8 by omega)
  have Pw : ((Nat.primeCounting (3 * n / 8 / 30) : ℕ) : ℝ) ≤ ((3 * n / 8 / 30 : ℕ) : ℝ) := by
    exact_mod_cast a329733h3_pi_le_self _
  have Q1 := mul_le_mul_of_nonneg_left Lz (sub_nonneg.mpr M1)
  have Q2 := mul_le_mul_of_nonneg_left Lw (sub_nonneg.mpr M2)
  push_cast at P1 P2
  -- the prime
  rw [hn1] at sm
  have hY : (1.11 : ℝ) ≤ 0.92115 * ((n : ℝ) - 1) - 8.33 * √(n : ℝ) - 3 := by linarith
  set Y : ℝ := 0.92115 * ((n : ℝ) - 1) - 8.33 * √(n : ℝ) - 3 with hYdef
  set y : ℝ := Y / 1.11 - 1 with hy
  have hyY : 1.11 * y = Y - 1.11 := by rw [hy]; ring
  have hy0 : 0 ≤ y := by linarith
  have Ty := a329733h3_theta_le y hy0
  have hlt : θ y < θ (((n - 1 : ℕ) : ℕ) : ℝ) := by
    rw [hn1]; linarith
  obtain ⟨p, hp, hyp, hpm⟩ := a329733h3_prime_between y _ hlt
  rw [hn1] at hpm
  have hpn : p < n := by
    have : (p : ℝ) < n := by linarith
    exact_mod_cast this
  have Mp : ((Nat.primeCounting (3 * p) : ℕ) : ℝ) ≤ Nat.primeCounting (3 * n) := by
    exact_mod_cast Nat.monotone_primeCounting (show 3 * p ≤ 3 * n by omega)
  have key : (n : ℝ) + 10 + 2 * (Nat.primeCounting (3 * p) : ℝ) < 2 * p := by
    linarith
  have key' : n + 10 + 2 * Nat.primeCounting (3 * p) < 2 * p := by exact_mod_cast key
  have h972 : 972 ≤ p := by
    have : (972 : ℝ) < p := by linarith
    exact_mod_cast this.le
  exact ⟨p, hpn, hp, h972, by omega⟩

/-! ## Finite range: bitset sieve and bit counting -/

/-- Comb with `2 ^ k` teeth of period `t`, built by doubling. -/
def a329733h3_comb (t k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun i c => Nat.add c (Nat.shiftLeft c (Nat.mul t (Nat.pow 2 i)))) k

theorem a329733h3_comb_succ (t k : ℕ) :
    a329733h3_comb t (k + 1) = 2 ^ (t * 2 ^ k) * a329733h3_comb t k + a329733h3_comb t k := by
  show Nat.add (a329733h3_comb t k) (Nat.shiftLeft (a329733h3_comb t k) (Nat.mul t (Nat.pow 2 k))) = _
  rw [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_eq, Nat.pow_eq]
  ring

theorem a329733h3_comb_geom (t : ℕ) : ∀ k, a329733h3_comb t k * (2 ^ t - 1) + 1 = 2 ^ (t * 2 ^ k) := by
  intro k
  induction k with
  | zero =>
    show 1 * (2 ^ t - 1) + 1 = 2 ^ (t * 2 ^ 0)
    rw [pow_zero, mul_one, one_mul, Nat.sub_add_cancel Nat.one_le_two_pow]
  | succ k ih =>
    rw [a329733h3_comb_succ]
    have e : t * 2 ^ (k + 1) = t * 2 ^ k + t * 2 ^ k := by rw [pow_succ]; ring
    rw [e, pow_add]
    calc (2 ^ (t * 2 ^ k) * a329733h3_comb t k + a329733h3_comb t k) * (2 ^ t - 1) + 1
        = 2 ^ (t * 2 ^ k) * (a329733h3_comb t k * (2 ^ t - 1)) + (a329733h3_comb t k * (2 ^ t - 1) + 1) := by ring
      _ = 2 ^ (t * 2 ^ k) * (a329733h3_comb t k * (2 ^ t - 1)) + 2 ^ (t * 2 ^ k) := by rw [ih]
      _ = 2 ^ (t * 2 ^ k) * (a329733h3_comb t k * (2 ^ t - 1) + 1) := by ring
      _ = 2 ^ (t * 2 ^ k) * 2 ^ (t * 2 ^ k) := by rw [ih]

theorem a329733h3_comb_bit (t R : ℕ) (ht : 0 < t) (hR : R < 2 ^ t) :
    ∀ k j, (a329733h3_comb t k * R).testBit j = true → R.testBit (j % t) = true := by
  intro k
  induction k with
  | zero =>
    intro j h
    have h0 : a329733h3_comb t 0 = 1 := rfl
    rw [h0, one_mul] at h
    have hj : j < t := by
      by_contra hj
      have hlt : R < 2 ^ j := lt_of_lt_of_le hR (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at h
      exact absurd h (by decide)
    rwa [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    intro j h
    have hlt : a329733h3_comb t k * R < 2 ^ (t * 2 ^ k) := by
      have g := a329733h3_comb_geom t k
      have : a329733h3_comb t k * R ≤ a329733h3_comb t k * (2 ^ t - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rw [a329733h3_comb_succ, add_mul, mul_assoc, Nat.testBit_two_pow_mul_add _ hlt] at h
    split_ifs at h with hj
    · exact ih j h
    · have := ih _ h
      rwa [Nat.sub_mul_mod (by omega)] at this

def a329733h3_L : ℕ := 730617

/-- Bits `lo, ..., hi - 1`. -/
def a329733h3_mask (lo hi : ℕ) : ℕ := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub hi lo)) 1) lo

def a329733h3_sieveStep (acc p : ℕ) : ℕ :=
  Nat.xor acc (Nat.land acc
    (Nat.shiftLeft (a329733h3_comb p (Nat.succ (Nat.log2 (Nat.div a329733h3_L p)))) (Nat.mul 2 p)))

def a329733h3_sp : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853]

/-- Every prime up to `L` is a bit of `S`. -/
def a329733h3_S : ℕ := List.foldl a329733h3_sieveStep (a329733h3_mask 2 (Nat.succ a329733h3_L)) a329733h3_sp

theorem a329733h3_mask_bit (lo hi j : ℕ) (h1 : lo ≤ j) (h2 : j < hi) :
    (a329733h3_mask lo hi).testBit j = true := by
  show (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub hi lo)) 1) lo).testBit j = true
  simp only [Nat.shiftLeft_eq', Nat.sub_eq, Nat.one_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem a329733h3_sieveStep_keep (acc p q : ℕ) (hp : 2 ≤ p) (hq : q.Prime) (h : acc.testBit q = true) :
    (a329733h3_sieveStep acc p).testBit q = true := by
  have e : a329733h3_sieveStep acc p = acc ^^^ (acc &&&
      ((a329733h3_comb p (Nat.succ (Nat.log2 (Nat.div a329733h3_L p))) * 1) <<< (2 * p))) := by
    rw [mul_one]; rfl
  have hbit : (((a329733h3_comb p (Nat.succ (Nat.log2 (Nat.div a329733h3_L p))) * 1) <<< (2 * p)).testBit q)
      = false := by
    rw [Nat.testBit_shiftLeft]
    by_cases hq2 : 2 * p ≤ q
    · cases hb : (a329733h3_comb p (Nat.succ (Nat.log2 (Nat.div a329733h3_L p))) * 1).testBit (q - 2 * p) with
      | false => simp
      | true =>
        exfalso
        have h1 := a329733h3_comb_bit p 1 (by omega) (Nat.one_lt_two_pow (by omega)) _ _ hb
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
        have hdvd : p ∣ q := by
          have h5 : p ∣ q - 2 * p := Nat.dvd_of_mod_eq_zero h1
          have h3 : q = (q - 2 * p) + p * 2 := by omega
          rw [h3]; exact dvd_add h5 (dvd_mul_right p 2)
        rcases (Nat.dvd_prime hq).mp hdvd with h4 | h4 <;> omega
    · simp [hq2]
  rw [e, Nat.testBit_xor, Nat.testBit_and, h, hbit]
  rfl

theorem a329733h3_sieve_fold (q : ℕ) (hq : q.Prime) : ∀ (l : List ℕ) (acc : ℕ), (∀ p ∈ l, 2 ≤ p) →
    acc.testBit q = true → (l.foldl a329733h3_sieveStep acc).testBit q = true := by
  intro l
  induction l with
  | nil => intro acc _ h; exact h
  | cons p l ih =>
    intro acc hl h
    exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (a329733h3_sieveStep_keep acc p q (hl p (by simp)) hq h)

theorem a329733h3_sp_ge : ∀ p ∈ a329733h3_sp, 2 ≤ p := by decide +kernel

theorem a329733h3_S_prime (q : ℕ) (hq : q.Prime) (hqL : q ≤ a329733h3_L) : a329733h3_S.testBit q = true := by
  unfold a329733h3_S
  exact a329733h3_sieve_fold q hq a329733h3_sp _ a329733h3_sp_ge
    (a329733h3_mask_bit 2 _ q hq.two_le (Nat.lt_succ_of_le hqL))

/-! SWAR popcount with proof. -/

/-- digit sum in base `2 ^ w` -/
def a329733h3_dsum (w : ℕ) (V : ℕ) : ℕ :=
  if h : V = 0 ∨ w = 0 then V else V % 2 ^ w + a329733h3_dsum w (V / 2 ^ w)
termination_by V
decreasing_by
  apply Nat.div_lt_self (by omega)
  exact Nat.one_lt_two_pow (by omega)

theorem a329733h3_dsum_eq (w V : ℕ) (hw : 0 < w) : a329733h3_dsum w V = V % 2 ^ w + a329733h3_dsum w (V / 2 ^ w) := by
  rcases Nat.eq_zero_or_pos V with rfl | hV
  · have h0 : a329733h3_dsum w 0 = 0 := by rw [a329733h3_dsum]; simp
    simp [h0]
  · rw [a329733h3_dsum, dif_neg (by omega)]

theorem a329733h3_dsum_add (w a c : ℕ) (hw : 0 < w) (ha : a < 2 ^ w) :
    a329733h3_dsum w (a + 2 ^ w * c) = a + a329733h3_dsum w c := by
  rw [a329733h3_dsum_eq w _ hw]
  have h2 : 0 < 2 ^ w := by positivity
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ h2,
    Nat.div_eq_of_lt ha, zero_add]

/-- one SWAR level: add neighbouring fields of width `w` into fields of width `2w` -/
def a329733h3_step (w M V : ℕ) : ℕ := Nat.add (Nat.land V M) (Nat.land (Nat.shiftRight V w) M)

/-- `M` holds `K` blocks `2 ^ w - 1` with period `2w` -/
def a329733h3_good (w : ℕ) : ℕ → ℕ → Prop
  | 0, M => M = 0
  | K + 1, M => M % 2 ^ (2 * w) = 2 ^ w - 1 ∧ a329733h3_good w K (M / 2 ^ (2 * w))

theorem a329733h3_land_split (x y k : ℕ) :
    x &&& y = (x % 2 ^ k &&& y % 2 ^ k) + 2 ^ k * (x / 2 ^ k &&& y / 2 ^ k) := by
  conv_lhs => rw [← Nat.mod_add_div (x &&& y) (2 ^ k)]
  rw [Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]

theorem a329733h3_step_split (w M V : ℕ) (hw : 0 < w) (hM : M % 2 ^ (2 * w) = 2 ^ w - 1) :
    a329733h3_step w M V = (V % 2 ^ w + V / 2 ^ w % 2 ^ w) + 2 ^ (2 * w) *
      a329733h3_step w (M / 2 ^ (2 * w)) (V / 2 ^ (2 * w)) := by
  unfold a329733h3_step
  rw [Nat.add_eq, Nat.add_eq, Nat.land_eq, Nat.land_eq, Nat.land_eq, Nat.land_eq,
    Nat.shiftRight_eq, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    a329733h3_land_split V M (2 * w), a329733h3_land_split (V / 2 ^ w) M (2 * w), hM,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have e1 : V % 2 ^ (2 * w) % 2 ^ w = V % 2 ^ w :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have e2 : V / 2 ^ w % 2 ^ (2 * w) % 2 ^ w = V / 2 ^ w % 2 ^ w :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have e3 : V / 2 ^ w / 2 ^ (2 * w) = V / 2 ^ (2 * w) / 2 ^ w := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [e1, e2, e3]
  ring

theorem a329733h3_step_dsum (w : ℕ) (hw : 0 < w) : ∀ K M V, a329733h3_good w K M → V < 2 ^ (2 * w * K) →
    a329733h3_dsum (2 * w) (a329733h3_step w M V) = a329733h3_dsum w V ∧ a329733h3_step w M V < 2 ^ (2 * w * K) := by
  intro K
  induction K with
  | zero =>
    intro M V _ hV
    have : V = 0 := by simpa using hV
    subst this
    simp [a329733h3_step, a329733h3_dsum]
  | succ K ih =>
    intro M V hM hV
    obtain ⟨h1, h2⟩ := hM
    have hV' : V / 2 ^ (2 * w) < 2 ^ (2 * w * K) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      rwa [show 2 * w * K + 2 * w = 2 * w * (K + 1) by ring]
    obtain ⟨ih1, ih2⟩ := ih _ _ h2 hV'
    have ha : V % 2 ^ w + V / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have := Nat.mod_lt V (show 0 < 2 ^ w by positivity)
      have := Nat.mod_lt (V / 2 ^ w) (show 0 < 2 ^ w by positivity)
      have : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      have : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      nlinarith
    rw [a329733h3_step_split w M V hw h1]
    constructor
    · rw [a329733h3_dsum_add _ _ _ (by omega) ha, ih1, a329733h3_dsum_eq w V hw, a329733h3_dsum_eq w (V / 2 ^ w) hw,
        Nat.div_div_eq_div_mul, ← pow_add, show w + w = 2 * w by ring]
      ring
    · have : 2 ^ (2 * w * (K + 1)) = 2 ^ (2 * w) * 2 ^ (2 * w * K) := by
        rw [← pow_add]; ring_nf
      rw [this]
      nlinarith

/-- `1 + 2^t + ... + 2^(t(K-1))` -/
def a329733h3_geo (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => 1 + 2 ^ t * a329733h3_geo t K

theorem a329733h3_geo_add (t a b : ℕ) : a329733h3_geo t (a + b) = a329733h3_geo t a + 2 ^ (t * a) * a329733h3_geo t b := by
  induction a with
  | zero => simp [a329733h3_geo]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, a329733h3_geo, ih, a329733h3_geo, mul_add, ← mul_assoc, ← pow_add,
      show t + t * a = t * (a + 1) by ring]
    ring

/-- Comb with `2 ^ k` teeth of period `t`, built by doubling. -/
def a329733h3_combg (t k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun i c => Nat.add c (Nat.shiftLeft c (Nat.mul t (Nat.pow 2 i)))) k

theorem a329733h3_combg_geo (t k : ℕ) : a329733h3_combg t k = a329733h3_geo t (2 ^ k) := by
  induction k with
  | zero => simp [a329733h3_combg, a329733h3_geo]
  | succ k ih =>
    show Nat.add (a329733h3_combg t k) (Nat.shiftLeft (a329733h3_combg t k) (Nat.mul t (Nat.pow 2 k))) = _
    rw [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_eq, Nat.pow_eq, ih, pow_succ, mul_two, a329733h3_geo_add]
    ring

theorem a329733h3_good_geo (w : ℕ) : ∀ K, a329733h3_good w K ((2 ^ w - 1) * a329733h3_geo (2 * w) K) := by
  intro K
  induction K with
  | zero => simp [a329733h3_good, a329733h3_geo]
  | succ K ih =>
    have hlt : 2 ^ w - 1 < 2 ^ (2 * w) := by
      have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 2 ^ w := by positivity
      omega
    have e : (2 ^ w - 1) * a329733h3_geo (2 * w) (K + 1)
        = (2 ^ w - 1) + 2 ^ (2 * w) * ((2 ^ w - 1) * a329733h3_geo (2 * w) K) := by
      simp only [a329733h3_geo]; ring
    refine ⟨?_, ?_⟩
    · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      exact ih

/-- SWAR mask for field width `2 ^ i` inside `2 ^ E` bits -/
def a329733h3_swmask (E i : ℕ) : ℕ :=
  Nat.mul (Nat.sub (Nat.pow 2 (Nat.pow 2 i)) 1) (a329733h3_combg (Nat.pow 2 (Nat.succ i)) (Nat.sub (Nat.sub E i) 1))

/-- after `i` levels -/
def a329733h3_iter (E V : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) V (fun i acc => a329733h3_step (Nat.pow 2 i) (a329733h3_swmask E i) acc)

/-- popcount of `V < 2 ^ (2 ^ E)` -/
def a329733h3_pop (E V : ℕ) : ℕ := a329733h3_iter E V E

theorem a329733h3_iter_spec (E V : ℕ) (hV : V < 2 ^ (2 ^ E)) : ∀ i, i ≤ E →
    a329733h3_dsum (2 ^ i) (a329733h3_iter E V i) = a329733h3_dsum 1 V ∧ a329733h3_iter E V i < 2 ^ (2 ^ E) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨by simp [a329733h3_iter], hV⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hK : 2 * 2 ^ i * 2 ^ (E - i - 1) = 2 ^ E := by
      rw [show 2 * 2 ^ i = 2 ^ (i + 1) by ring, ← pow_add]; congr 1; omega
    have hg : a329733h3_good (2 ^ i) (2 ^ (E - i - 1)) (a329733h3_swmask E i) := by
      have := a329733h3_good_geo (2 ^ i) (2 ^ (E - i - 1))
      have e2 : Nat.pow 2 (Nat.succ i) = 2 * 2 ^ i := by rw [Nat.pow_eq, Nat.pow_succ]; ring
      unfold a329733h3_swmask
      rw [e2, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq, Nat.pow_eq, Nat.sub_eq, Nat.sub_eq, a329733h3_combg_geo]
      exact this
    have := a329733h3_step_dsum (2 ^ i) (by positivity) _ _ _ hg (by rw [hK]; exact h2)
    rw [hK] at this
    show a329733h3_dsum (2 ^ (i + 1)) (a329733h3_step (Nat.pow 2 i) (a329733h3_swmask E i) (a329733h3_iter E V i)) = _ ∧ _
    rw [Nat.pow_eq, show 2 ^ (i + 1) = 2 * 2 ^ i by ring, this.1, h1]
    exact ⟨rfl, this.2⟩

theorem a329733h3_pop_eq (E V : ℕ) (hV : V < 2 ^ (2 ^ E)) : a329733h3_pop E V = a329733h3_dsum 1 V := by
  obtain ⟨h1, h2⟩ := a329733h3_iter_spec E V hV E le_rfl
  unfold a329733h3_pop
  rw [← h1, a329733h3_dsum_eq _ _ (by positivity), Nat.mod_eq_of_lt h2, Nat.div_eq_of_lt h2]
  simp [a329733h3_dsum]

/-- number of set bits below `X` -/
def a329733h3_cnt (n X : ℕ) : ℕ := ((Finset.range X).filter (fun j => n.testBit j = true)).card

theorem a329733h3_cnt_succ (n X : ℕ) : a329733h3_cnt n (X + 1) ≤ n % 2 + a329733h3_cnt (n / 2) X := by
  unfold a329733h3_cnt
  have hsub : (Finset.range (X + 1)).filter (fun j => n.testBit j = true) ⊆
      (if n % 2 = 1 then {0} else ∅) ∪
        ((Finset.range X).filter (fun j => (n / 2).testBit j = true)).image (fun j => j + 1) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rcases j with _ | j
    · have : n % 2 = 1 := by rw [Nat.testBit_zero] at hj; simpa using hj.2
      simp [this]
    · rw [Nat.testBit_succ] at hj
      apply Finset.mem_union_right
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨j, ⟨by omega, hj.2⟩, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  have hc := Nat.mod_two_eq_zero_or_one n
  refine Nat.add_le_add ?_ Finset.card_image_le
  split_ifs with h <;> simp <;> omega

theorem a329733h3_cnt_le_dsum (X : ℕ) : ∀ n, a329733h3_cnt n X ≤ a329733h3_dsum 1 n := by
  induction X with
  | zero => intro n; simp [a329733h3_cnt]
  | succ X ih =>
    intro n
    rw [a329733h3_dsum_eq 1 n (by norm_num)]
    have := a329733h3_cnt_succ n X
    have := ih (n / 2)
    simp only [pow_one]
    omega

theorem a329733h3_cnt_le_pop (E V X : ℕ) (hV : V < 2 ^ (2 ^ E)) : a329733h3_cnt V X ≤ a329733h3_pop E V := by
  rw [a329733h3_pop_eq E V hV]; exact a329733h3_cnt_le_dsum X V


theorem a329733h3_seg (S a b c : ℕ) (hab : a ≤ b) (hlen : b - a ≤ 2 ^ 18)
    (h : a329733h3_pop 18 (Nat.land (Nat.shiftRight S a) (Nat.sub (Nat.pow 2 (Nat.sub b a)) 1)) ≤ c) :
    a329733h3_cnt S b ≤ a329733h3_cnt S a + c := by
  have hlt : Nat.land (Nat.shiftRight S a) (Nat.sub (Nat.pow 2 (Nat.sub b a)) 1) < 2 ^ (2 ^ 18) := by
    rw [Nat.land_eq, Nat.sub_eq, Nat.pow_eq, Nat.sub_eq, Nat.and_two_pow_sub_one_eq_mod]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hlen)
  have hs := le_trans (a329733h3_cnt_le_pop 18 _ (b - a) hlt) h
  unfold a329733h3_cnt at hs ⊢
  have hr : range b = range a ∪ Ico a b := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  rw [hr, Finset.filter_union]
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (le_trans ?_ hs) _)
  calc ((Ico a b).filter (fun j => S.testBit j = true)).card
      ≤ (((range (b - a)).filter (fun j => (Nat.land (Nat.shiftRight S a)
          (Nat.sub (Nat.pow 2 (Nat.sub b a)) 1)).testBit j = true)).image (fun i => i + a)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [mem_filter, mem_Ico] at hj
        simp only [mem_image, mem_filter, mem_range]
        refine ⟨j - a, ⟨by omega, ?_⟩, by omega⟩
        rw [Nat.land_eq, Nat.shiftRight_eq, Nat.sub_eq, Nat.pow_eq, Nat.sub_eq, Nat.testBit_and,
          Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, show a + (j - a) = j by omega, hj.2]
        simp; omega
    _ ≤ _ := Finset.card_image_le


/-- consecutive segment counts; the bound list holds cumulative counts. -/
def a329733h3_chk (S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (b, U) :: rest, a, V =>
    Nat.ble a b && Nat.ble V U && Nat.ble (Nat.sub b a) 262144 &&
      Nat.ble (a329733h3_pop 18 (Nat.land (Nat.shiftRight S a) (Nat.sub (Nat.pow 2 (Nat.sub b a)) 1)))
        (U - V) &&
      a329733h3_chk S rest b U

theorem a329733h3_chk_sound (S : ℕ) : ∀ (l : List (ℕ × ℕ)) (a V : ℕ), a329733h3_cnt S a ≤ V →
    a329733h3_chk S l a V = true → ∀ bU ∈ l, a329733h3_cnt S bU.1 ≤ bU.2 := by
  intro l
  induction l with
  | nil => intro a V _ _ bU hm; simp at hm
  | cons x rest ih =>
    obtain ⟨b, U⟩ := x
    intro a V hV h bU hm
    simp only [a329733h3_chk, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hab, hVU⟩, hlen⟩, hp⟩, hr⟩ := h
    have hb : a329733h3_cnt S b ≤ U := by
      have := a329733h3_seg S a b (U - V) hab (by rw [Nat.sub_eq] at hlen; omega) hp
      omega
    rcases List.mem_cons.mp hm with e | e
    · subst e; exact hb
    · exact ih b U hb hr bU e

def a329733h3_segs : List (ℕ × ℕ) := [(29920, 3239), (40372, 4235), (55300, 5616), (76864, 7556), (108328, 10305), (154780, 14254), (223960, 19934), (328270, 28268), (486880, 40518), (730618, 58826)]

theorem a329733h3_chk_run : a329733h3_chk a329733h3_S a329733h3_segs 0 0 = true := by decide +kernel

theorem a329733h3_pi_le_cnt (x : ℕ) (hx : x ≤ a329733h3_L) :
    Nat.primeCounting x ≤ a329733h3_cnt a329733h3_S (x + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, a329733h3_cnt]
  apply Finset.card_le_card
  intro p hp
  simp only [mem_filter, mem_range] at hp ⊢
  exact ⟨hp.1, a329733h3_S_prime p hp.2 (by omega)⟩

theorem a329733h3_pi_bound (q U : ℕ) (hq : 3 * q ≤ a329733h3_L) (hm : (3 * q + 1, U) ∈ a329733h3_segs) :
    Nat.primeCounting (3 * q) ≤ U :=
  le_trans (a329733h3_pi_le_cnt _ hq)
    (a329733h3_chk_sound a329733h3_S a329733h3_segs 0 0 (by simp [a329733h3_cnt]) a329733h3_chk_run _ hm)

theorem a329733h3_use (n q U : ℕ) (hq : q.Prime) (hL : 3 * q ≤ a329733h3_L)
    (hm : (3 * q + 1, U) ∈ a329733h3_segs) (h1 : q < n) (h2 : 972 ≤ q) (h3 : n + 10 + 2 * U ≤ 2 * q) :
    ∃ p < n, p.Prime ∧ 972 ≤ p ∧ n + 9 ≤ 2 * p - 1 - 2 * Nat.primeCounting (3 * p) := by
  have := a329733h3_pi_bound q U hL hm
  exact ⟨q, h1, hq, h2, by omega⟩

theorem a329733h3_small (n : ℕ) (h0 : 10000 ≤ n) (h1 : n < 350000) :
    ∃ p < n, p.Prime ∧ 972 ≤ p ∧ n + 9 ≤ 2 * p - 1 - 2 * Nat.primeCounting (3 * p) := by
  by_cases c9973 : n ≤ 13457
  · exact a329733h3_use n 9973 3239 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  by_cases c13457 : n ≤ 18433
  · exact a329733h3_use n 13457 4235 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  by_cases c18433 : n ≤ 25621
  · exact a329733h3_use n 18433 5616 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  by_cases c25621 : n ≤ 36109
  · exact a329733h3_use n 25621 7556 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  by_cases c36109 : n ≤ 51593
  · exact a329733h3_use n 36109 10305 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  by_cases c51593 : n ≤ 74653
  · exact a329733h3_use n 51593 14254 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  by_cases c74653 : n ≤ 109423
  · exact a329733h3_use n 74653 19934 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  by_cases c109423 : n ≤ 162293
  · exact a329733h3_use n 109423 28268 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  by_cases c162293 : n ≤ 243539
  · exact a329733h3_use n 162293 40518 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  by_cases c243539 : n ≤ 369409
  · exact a329733h3_use n 243539 58826 (by norm_num) (by unfold a329733h3_L; norm_num)
      (by unfold a329733h3_segs; simp) (by omega) (by norm_num) (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a329733_R1_H1_R1.H3 := by
  intro n hn
  rcases Nat.lt_or_ge n 350000 with h | h
  · exact a329733h3_small n hn h
  · exact a329733h3_big n h
