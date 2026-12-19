import OMAReductions.R_oeis_a396456_R1
import Mathlib

/-! Uses the Chebyshev factorial weight inequalities developed in the checked A357741 rank proof. The new zero-mean weights and their pointwise bounds are verified in the kernel. -/

open Real Finset ArithmeticFunction

namespace A357741Chebyshev

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

end A357741Chebyshev

namespace A357741Chebyshev

/-- `g y = y log y - y`. -/
noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

end A357741Chebyshev

namespace A357741Chebyshev

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push_neg at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

end A357741Chebyshev

namespace A357741Chebyshev

end A357741Chebyshev

/-! ## Generic Chebyshev-type weight systems (for intervals `(x, (1+1/k) x]` with `k > 5`) -/

namespace A357741Chebyshev

/-- A weight system: a list of pairs `(d, c)`, meaning `∑ c ⌊t/d⌋`. -/
abbrev Weights := List (ℕ × ℤ)

def fW : Weights → ℕ → ℤ
  | [], _ => 0
  | p :: W, k => p.2 * ((k / p.1 : ℕ) : ℤ) + fW W k

noncomputable def CW : Weights → ℕ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * T (N / p.1) + CW W N

theorem CW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℕ) :
    CW W N = ∑ n ∈ Ioc 0 N, Λ n * (fW W (N / n) : ℝ) := by
  induction W with
  | nil => simp [CW, fW]
  | cons p W ih =>
    rw [CW, ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), T_div N p.1 (hW p (by simp)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

/-- Runs: a list of triples `(α, β, w)`, meaning `w · 1[α ≤ t < β]`. -/
abbrev Runs := List (ℕ × ℕ × ℕ)

def hR : Runs → ℕ → ℤ
  | [], _ => 0
  | r :: R, k => (if r.1 ≤ k ∧ k < r.2.1 then (r.2.2 : ℤ) else 0) + hR R k

noncomputable def SR : Runs → ℕ → ℝ
  | [], _ => 0
  | r :: R, N => (r.2.2 : ℝ) * (S (N / r.1) - S (N / r.2.1)) + SR R N

theorem run_sum (α β N : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ β) :
    ∑ n ∈ Ioc 0 N, Λ n * (if α ≤ N / n ∧ N / n < β then (1 : ℝ) else 0) = S (N / α) - S (N / β) := by
  rw [S_sub _ _ (Nat.div_le_div_left h2 (by omega))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hα, hβ⟩
      refine ⟨?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by have := (Nat.div_lt_iff_lt_mul hn0).mp hβ; linarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by have := (Nat.le_div_iff_mul_le hn0).mp hα; linarith)
    · rintro ⟨hlo, hhi⟩
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hnN : n ≤ N := hhi.trans (Nat.div_le_self N α)
      refine ⟨⟨hn0, hnN⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hn0).mpr
          (by have := (Nat.le_div_iff_mul_le (by omega)).mp hhi; linarith)
      · exact (Nat.div_lt_iff_lt_mul hn0).mpr
          (by have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlo; linarith)

theorem SR_eq (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Λ n * (hR R (N / n) : ℝ) = SR R N := by
  induction R with
  | nil => simp [hR, SR]
  | cons r R ih =>
    have hr := hR1 r (by simp)
    rw [SR, ← ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq)),
      ← run_sum r.1 r.2.1 N hr.1 hr.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hR, Int.cast_add]
    split_ifs <;> push_cast <;> ring

/-- Lower-bound structure: if `fW + hR ≤ Q` pointwise, then `CW + SR ≤ Q ψ`. -/
theorem lower_struct (W : Weights) (R : Runs) (Q : ℕ) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q) (N : ℕ) :
    CW W N + SR R N ≤ Q * S N := by
  rw [CW_eq W hW, ← SR_eq R hR1, ← Finset.sum_add_distrib, S, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (fW W (N / n) : ℝ) + (hR R (N / n) : ℝ) ≤ Q := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-- Upper-bound structure: if `hR ≤ fW` pointwise, then `SR ≤ CW`. -/
theorem upper_struct (W : Weights) (R : Runs) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR R k ≤ fW W k) (N : ℕ) :
    SR R N ≤ CW W N := by
  rw [CW_eq W hW, ← SR_eq R hR1]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (hR R (N / n) : ℝ) ≤ (fW W (N / n) : ℝ) := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-! ### Periodicity: pointwise conditions from finitely many checks -/

theorem fW_add (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (k : ℕ) :
    fW W (P + k) = fW W P + fW W k := by
  induction W with
  | nil => simp [fW]
  | cons p W ih =>
    simp only [fW]
    rw [ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)),
      Nat.add_div_of_dvd_right (hP p (by simp))]
    push_cast; ring

theorem fW_periodic (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0) (k : ℕ) :
    fW W k = fW W (k % P) := by
  have key : ∀ q r, fW W (P * q + r) = fW W r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show P * (q + 1) + r = P + (P * q + r) by ring, fW_add W P hP, h0, zero_add, ih]
  conv_lhs => rw [← Nat.div_add_mod k P]
  exact key _ _

theorem hR_eq_zero (R : Runs) (B : ℕ) (hB : ∀ r ∈ R, r.2.1 ≤ B) (k : ℕ) (hk : B ≤ k) :
    hR R k = 0 := by
  induction R with
  | nil => simp [hR]
  | cons r R ih =>
    simp only [hR]
    rw [ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))]
    have := hB r (by simp)
    rw [if_neg (by omega)]; simp

/-- Lower pointwise condition from a finite certificate. -/
theorem lower_pt (W : Weights) (R : Runs) (Q P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0)
    (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → fW W k + hR R k ≤ Q)
    (hper : ∀ k < P, fW W k ≤ Q) : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, add_zero, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

/-- Upper pointwise condition from a finite certificate. -/
theorem upper_pt (W : Weights) (R : Runs) (P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0) (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → hR R k ≤ fW W k)
    (hper : ∀ k < P, 0 ≤ fW W k) : ∀ k, 1 ≤ k → hR R k ≤ fW W k := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

end A357741Chebyshev

namespace A357741Chebyshev

noncomputable def gW : Weights → ℝ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * g (N / p.1) + gW W N

noncomputable def meanW : Weights → ℝ
  | [] => 0
  | p :: W => (p.2 : ℝ) / p.1 + meanW W

noncomputable def KW : Weights → ℝ
  | [] => 0
  | p :: W => -((p.2 : ℝ) * Real.log p.1 / p.1) + KW W

noncomputable def absW : Weights → ℝ
  | [] => 0
  | p :: W => |(p.2 : ℝ)| + absW W

theorem gW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℝ) (hN : 0 < N) :
    gW W N = N * (Real.log N - 1) * meanW W + N * KW W := by
  induction W with
  | nil => simp [gW, meanW, KW]
  | cons p W ih =>
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    simp only [gW, meanW, KW]
    rw [ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), g, Real.log_div hN.ne' hd.ne']
    field_simp
    ring

theorem CW_ge (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    gW W N - absW W * (Real.log N + 1) ≤ CW W N := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem CW_le (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    CW W N ≤ gW W N + absW W * (Real.log N + 1) := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem meanW_mul (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (hW : ∀ p ∈ W, 0 < p.1) :
    (P : ℝ) * meanW W = fW W P := by
  induction W with
  | nil => simp [meanW, fW]
  | cons p W ih =>
    simp only [meanW, fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
      (fun q hq => hW q (List.mem_cons_of_mem _ hq)),
      Nat.cast_div (hP p (by simp)) (by exact_mod_cast (hW p (by simp)).ne')]
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    field_simp

/-- With mean zero (`fW W P = 0`), the weighted sum is `K_W · N` up to `O(log N)`. -/
theorem CW_bounds (W : Weights) (P : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (h0 : fW W P = 0) (N : ℕ) (hN : 1 ≤ N) :
    KW W * N - absW W * (Real.log N + 1) ≤ CW W N ∧
    CW W N ≤ KW W * N + absW W * (Real.log N + 1) := by
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hm : meanW W = 0 := by
    have := meanW_mul W P hP hW0
    rw [h0] at this
    have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
    simpa [hP'] using this
  have hg := gW_eq W hW0 N (by exact_mod_cast hN)
  rw [hm] at hg
  have a := CW_ge W hW N hN
  have b := CW_le W hW N hN
  constructor <;> nlinarith

end A357741Chebyshev

/-! ## Interval `(x, 7x/6]`: one bootstrap round with weights on divisors of 210 -/

namespace A357741Chebyshev

theorem log_le_sqrt' (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 7359 / 10000 * Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have he : (271813 / 100000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hs hepos)
  rw [Real.log_div hs.ne' hepos.ne', Real.log_exp] at h
  have h2 : Real.sqrt N / Real.exp 1 ≤ Real.sqrt N / (271813 / 100000) :=
    div_le_div_of_nonneg_left hs.le (by norm_num) he
  have h3 : Real.log (Real.sqrt N) ≤ Real.sqrt N / (271813 / 100000) := by linarith
  have h4 : Real.log N = 2 * Real.log (Real.sqrt N) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]; push_cast; ring
  rw [h4]; linarith

theorem log_pow_ratio (p a b : ℕ) (hp : 0 < p) :
    1 - (2 : ℝ) ^ b / (p : ℝ) ^ a ≤ a * Real.log p - b * Real.log 2 ∧
    a * Real.log p - b * Real.log 2 ≤ (p : ℝ) ^ a / 2 ^ b - 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : (0 : ℝ) < (p : ℝ) ^ a / 2 ^ b := by positivity
  have hl : Real.log ((p : ℝ) ^ a / 2 ^ b) = a * Real.log p - b * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hr
    rw [hl, inv_div] at this; exact this
  · have := Real.log_le_sub_one_of_pos hr
    rw [hl] at this; exact this

theorem log3_lo : (1098612247 : ℝ) / 1000000000 ≤ Real.log 3 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log3_hi : Real.log 3 ≤ (1098612331 : ℝ) / 1000000000 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log5_lo : (201179719 : ℝ) / 125000000 ≤ Real.log 5 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log5_hi : Real.log 5 ≤ (201179759 : ℝ) / 125000000 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log7_lo : (389181887 : ℝ) / 200000000 ≤ Real.log 7 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log7_hi : Real.log 7 ≤ (97295543 : ℝ) / 50000000 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log2_lo' : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
theorem log2_hi' : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le

theorem log_6 : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_10 : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_14 : Real.log 14 = Real.log 2 + Real.log 7 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_21 : Real.log 21 = Real.log 3 + Real.log 7 := by
  rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_35 : Real.log 35 = Real.log 5 + Real.log 7 := by
  rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by
  rw [show (42 : ℝ) = 2 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
  rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (105 : ℝ) = 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (210 : ℝ) = 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

end A357741Chebyshev

namespace A357741Chebyshev

theorem A_ge' : (92129 / 100000 : ℝ) ≤ A := by
  unfold A; linarith [log2_lo', log3_lo, log5_lo]

theorem one_le_sqrt_nat (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hN)

theorem floor_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

end A357741Chebyshev

namespace A357741Chebyshev

/-- Generic prime chain with ratio `u / v`. -/
def chainR (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR u v b t

theorem chainR_cover (u v : ℕ) (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR u v a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push_neg at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

end A357741Chebyshev

/-! ## Interval `(x, 8x/7]` (tag 7): one bootstrap round, weights on divisors of 420 -/

namespace A357741Chebyshev

theorem log_20 : Real.log 20 = Real.log 2 + Real.log 2 + Real.log 5 := by
  rw [show (20 : ℝ) = 2 * 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_420 : Real.log 420 = Real.log 2 + Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (420 : ℝ) = 2 * 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

def WU7 : Weights := [(1, 1), (2, -1), (3, -1), (5, -1), (7, -1), (10, 1), (14, 1), (20, -1), (21, 1), (30, 1), (42, -1), (420, -1)]
def WL7 : Weights := [(1, 3), (2, -3), (3, -3), (5, -3), (6, 2), (7, -3), (10, 1), (14, 1), (21, 1), (35, 1), (42, -1), (70, -2), (105, -1), (210, 2)]
def RU7a : Runs := [(1, 6, 1)]
def RU7 : Runs := [(1, 6, 1), (13, 15, 1), (29, 35, 1), (31, 36, 1)]
def RL7 : Runs := [(1, 13, 2), (6, 11, 1), (14, 17, 2), (15, 17, 1), (15, 19, 2), (20, 23, 1), (20, 40, 1), (24, 29, 1)]

theorem WU7_pos : ∀ p ∈ WU7, 1 ≤ p.1 := by decide
theorem WU7_pos0 : ∀ p ∈ WU7, 0 < p.1 := by decide
theorem WU7_dvd : ∀ p ∈ WU7, p.1 ∣ 420 := by decide
set_option maxRecDepth 100000 in
theorem WU7_mean : fW WU7 420 = 0 := by decide

theorem WL7_pos : ∀ p ∈ WL7, 1 ≤ p.1 := by decide
theorem WL7_pos0 : ∀ p ∈ WL7, 0 < p.1 := by decide
theorem WL7_dvd : ∀ p ∈ WL7, p.1 ∣ 420 := by decide
set_option maxRecDepth 100000 in
theorem WL7_mean : fW WL7 420 = 0 := by decide

theorem RU7a_ok : ∀ r ∈ RU7a, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

theorem RU7_ok : ∀ r ∈ RU7, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

theorem RL7_ok : ∀ r ∈ RL7, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

set_option maxRecDepth 100000 in
theorem ptU7a : ∀ k, 1 ≤ k → hR RU7a k ≤ fW WU7 k :=
  upper_pt WU7 RU7a 420 6 (by norm_num) WU7_dvd WU7_mean (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem ptU7 : ∀ k, 1 ≤ k → hR RU7 k ≤ fW WU7 k :=
  upper_pt WU7 RU7 420 36 (by norm_num) WU7_dvd WU7_mean (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem ptL7 : ∀ k, 1 ≤ k → fW WL7 k + hR RL7 k ≤ 5 :=
  lower_pt WL7 RL7 5 420 40 (by norm_num) WL7_dvd WL7_mean (by decide) (by decide) (by decide)

theorem absW_WU7 : absW WU7 = 12 := by simp [absW, WU7]; norm_num
theorem absW_WL7 : absW WL7 = 27 := by simp [absW, WL7]; norm_num

theorem KW_WU7_le : KW WU7 ≤ ((8887 : ℝ) / 10000) := by
  simp only [KW, WU7]
  push_cast
  simp only [Real.log_one, log_6, log_10, log_14, log_20, log_21, log_30, log_35, log_42, log_70, log_105, log_210, log_420]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi]

theorem KW_WL7_ge : ((1439579 : ℝ) / 500000) ≤ KW WL7 := by
  simp only [KW, WL7]
  push_cast
  simp only [Real.log_one, log_6, log_10, log_14, log_20, log_21, log_30, log_35, log_42, log_70, log_105, log_210, log_420]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi]

set_option maxHeartbeats 4000000 in
theorem S_le_U0_7 (N : ℕ) : S N ≤ ((21329 : ℝ) / 20000) * N + 37 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct WU7 RU7a WU7_pos0 RU7a_ok ptU7a N
  simp only [SR, RU7a, Nat.div_one, Nat.cast_one, one_mul, add_zero] at hs
  have hc := (CW_bounds WU7 420 (by norm_num) WU7_dvd WU7_pos WU7_mean N hN).2
  rw [absW_WU7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WU7_le hN0
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hc hK ⊢
  linarith

set_option maxHeartbeats 8000000 in
theorem S_ge_L1_7 (N : ℕ) : ((11699 : ℝ) / 12500) * N - 66 * Real.sqrt N ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := lower_struct WL7 RL7 5 WL7_pos0 RL7_ok ptL7 N
  simp only [SR, RL7, Nat.div_one, add_zero] at hs
  have hc := (CW_bounds WL7 420 (by norm_num) WL7_dvd WL7_pos WL7_mean N hN).1
  rw [absW_WL7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WL7_ge hN0
  have i6 := S_ge (N / 6)
  have a6 : ((92129 : ℝ) / 100000) * ((N / 6 : ℕ) : ℝ) ≤ A * ((N / 6 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i14 := S_ge (N / 14)
  have a14 : ((92129 : ℝ) / 100000) * ((N / 14 : ℕ) : ℝ) ≤ A * ((N / 14 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i15 := S_ge (N / 15)
  have a15 : ((92129 : ℝ) / 100000) * ((N / 15 : ℕ) : ℝ) ≤ A * ((N / 15 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i20 := S_ge (N / 20)
  have a20 : ((92129 : ℝ) / 100000) * ((N / 20 : ℕ) : ℝ) ≤ A * ((N / 20 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i24 := S_ge (N / 24)
  have a24 : ((92129 : ℝ) / 100000) * ((N / 24 : ℕ) : ℝ) ≤ A * ((N / 24 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have u11 := S_le_U0_7 (N / 11)
  have u13 := S_le_U0_7 (N / 13)
  have u17 := S_le_U0_7 (N / 17)
  have u19 := S_le_U0_7 (N / 19)
  have u23 := S_le_U0_7 (N / 23)
  have u29 := S_le_U0_7 (N / 29)
  have u40 := S_le_U0_7 (N / 40)
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m11 : ((N / 11 : ℕ) : ℝ) ≤ (N : ℝ) / 11 := by
    have := floor_le N 11; push_cast at this; exact this
  have q11 : Real.sqrt ((N / 11 : ℕ) : ℝ) ≤ ((3017 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m13 : ((N / 13 : ℕ) : ℝ) ≤ (N : ℝ) / 13 := by
    have := floor_le N 13; push_cast at this; exact this
  have q13 : Real.sqrt ((N / 13 : ℕ) : ℝ) ≤ ((111 : ℝ) / 400) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m14 : ((N / 14 : ℕ) : ℝ) ≤ (N : ℝ) / 14 := by
    have := floor_le N 14; push_cast at this; exact this
  have q14 : Real.sqrt ((N / 14 : ℕ) : ℝ) ≤ ((1337 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m15 : ((N / 15 : ℕ) : ℝ) ≤ (N : ℝ) / 15 := by
    have := floor_le N 15; push_cast at this; exact this
  have q15 : Real.sqrt ((N / 15 : ℕ) : ℝ) ≤ ((2583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m17 : ((N / 17 : ℕ) : ℝ) ≤ (N : ℝ) / 17 := by
    have := floor_le N 17; push_cast at this; exact this
  have q17 : Real.sqrt ((N / 17 : ℕ) : ℝ) ≤ ((2427 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m19 : ((N / 19 : ℕ) : ℝ) ≤ (N : ℝ) / 19 := by
    have := floor_le N 19; push_cast at this; exact this
  have q19 : Real.sqrt ((N / 19 : ℕ) : ℝ) ≤ ((287 : ℝ) / 1250) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m20 : ((N / 20 : ℕ) : ℝ) ≤ (N : ℝ) / 20 := by
    have := floor_le N 20; push_cast at this; exact this
  have q20 : Real.sqrt ((N / 20 : ℕ) : ℝ) ≤ ((1119 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m23 : ((N / 23 : ℕ) : ℝ) ≤ (N : ℝ) / 23 := by
    have := floor_le N 23; push_cast at this; exact this
  have q23 : Real.sqrt ((N / 23 : ℕ) : ℝ) ≤ ((2087 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m24 : ((N / 24 : ℕ) : ℝ) ≤ (N : ℝ) / 24 := by
    have := floor_le N 24; push_cast at this; exact this
  have q24 : Real.sqrt ((N / 24 : ℕ) : ℝ) ≤ ((2043 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m29 : ((N / 29 : ℕ) : ℝ) ≤ (N : ℝ) / 29 := by
    have := floor_le N 29; push_cast at this; exact this
  have q29 : Real.sqrt ((N / 29 : ℕ) : ℝ) ≤ ((929 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m40 : ((N / 40 : ℕ) : ℝ) ≤ (N : ℝ) / 40 := by
    have := floor_le N 40; push_cast at this; exact this
  have q40 : Real.sqrt ((N / 40 : ℕ) : ℝ) ≤ ((1583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have g6 : (N : ℝ) / 6 - 1 < ((N / 6 : ℕ) : ℝ) := by
    have := cast_div_gt N 6; push_cast at this; exact this
  have l6 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 6)
  have g14 : (N : ℝ) / 14 - 1 < ((N / 14 : ℕ) : ℝ) := by
    have := cast_div_gt N 14; push_cast at this; exact this
  have l14 : Real.log ((N / 14 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 14)
  have g15 : (N : ℝ) / 15 - 1 < ((N / 15 : ℕ) : ℝ) := by
    have := cast_div_gt N 15; push_cast at this; exact this
  have l15 : Real.log ((N / 15 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 15)
  have g20 : (N : ℝ) / 20 - 1 < ((N / 20 : ℕ) : ℝ) := by
    have := cast_div_gt N 20; push_cast at this; exact this
  have l20 : Real.log ((N / 20 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 20)
  have g24 : (N : ℝ) / 24 - 1 < ((N / 24 : ℕ) : ℝ) := by
    have := cast_div_gt N 24; push_cast at this; exact this
  have l24 : Real.log ((N / 24 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 24)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hs hc hK ⊢
  linarith

set_option maxHeartbeats 8000000 in
theorem S_le_U1_7 (N : ℕ) : S N ≤ ((106253 : ℝ) / 100000) * N + 150 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct WU7 RU7 WU7_pos0 RU7_ok ptU7 N
  simp only [SR, RU7, Nat.div_one, Nat.cast_one, one_mul, add_zero] at hs
  have hc := (CW_bounds WU7 420 (by norm_num) WU7_dvd WU7_pos WU7_mean N hN).2
  rw [absW_WU7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WU7_le hN0
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have i13 := S_ge_L1_7 (N / 13)
  have u15 := S_le_U0_7 (N / 15)
  have i29 := S_ge_L1_7 (N / 29)
  have u35 := S_le_U0_7 (N / 35)
  have i31 := S_ge_L1_7 (N / 31)
  have u36 := S_le_U0_7 (N / 36)
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m13 : ((N / 13 : ℕ) : ℝ) ≤ (N : ℝ) / 13 := by
    have := floor_le N 13; push_cast at this; exact this
  have q13 : Real.sqrt ((N / 13 : ℕ) : ℝ) ≤ ((111 : ℝ) / 400) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m15 : ((N / 15 : ℕ) : ℝ) ≤ (N : ℝ) / 15 := by
    have := floor_le N 15; push_cast at this; exact this
  have q15 : Real.sqrt ((N / 15 : ℕ) : ℝ) ≤ ((2583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m29 : ((N / 29 : ℕ) : ℝ) ≤ (N : ℝ) / 29 := by
    have := floor_le N 29; push_cast at this; exact this
  have q29 : Real.sqrt ((N / 29 : ℕ) : ℝ) ≤ ((929 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m31 : ((N / 31 : ℕ) : ℝ) ≤ (N : ℝ) / 31 := by
    have := floor_le N 31; push_cast at this; exact this
  have q31 : Real.sqrt ((N / 31 : ℕ) : ℝ) ≤ ((899 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m35 : ((N / 35 : ℕ) : ℝ) ≤ (N : ℝ) / 35 := by
    have := floor_le N 35; push_cast at this; exact this
  have q35 : Real.sqrt ((N / 35 : ℕ) : ℝ) ≤ ((423 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m36 : ((N / 36 : ℕ) : ℝ) ≤ (N : ℝ) / 36 := by
    have := floor_le N 36; push_cast at this; exact this
  have q36 : Real.sqrt ((N / 36 : ℕ) : ℝ) ≤ ((417 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have g13 : (N : ℝ) / 13 - 1 < ((N / 13 : ℕ) : ℝ) := by
    have := cast_div_gt N 13; push_cast at this; exact this
  have l13 : Real.log ((N / 13 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 13)
  have g29 : (N : ℝ) / 29 - 1 < ((N / 29 : ℕ) : ℝ) := by
    have := cast_div_gt N 29; push_cast at this; exact this
  have l29 : Real.log ((N / 29 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 29)
  have g31 : (N : ℝ) / 31 - 1 < ((N / 31 : ℕ) : ℝ) := by
    have := cast_div_gt N 31; push_cast at this; exact this
  have l31 : Real.log ((N / 31 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 31)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hs hc hK ⊢
  linarith

end A357741Chebyshev

/-! A packed certificate for all values of a periodic combination of floors. -/
namespace PackedFloor
open scoped BigOperators

def geom (b n : ℕ) : ℕ := (b^n-1)/(b-1)

theorem geom_mul (b n : ℕ) (hb : 1 < b) :
    (∑ k ∈ Finset.range n, b^k)*(b-1)+1 = b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.add_mul]
    calc
      _ = b^n+b^n*(b-1) := by omega
      _ = b^n*((b-1)+1) := by rw [Nat.mul_add,mul_one,Nat.add_comm]
      _ = b^(n+1) := by rw [Nat.sub_add_cancel (by omega : 1≤b),pow_succ]

theorem geom_spec (b n : ℕ) (hb : 1 < b) :
    geom b n = ∑ k ∈ Finset.range n, b^k := by
  unfold geom
  apply Nat.div_eq_of_eq_mul_left (by omega)
  have t := geom_mul b n hb
  omega

theorem slot_ofDigits {w : ℕ} (hw : 0<w) {xs : List ℕ}
    (hb : ∀ x∈xs,x<2^w) {i : ℕ} (hi : i<xs.length) {j : ℕ} (hj : j<w) :
    (Nat.ofDigits (2^w) xs).testBit (w*i+j) = xs[i].testBit j := by
  have hbase : 1 < 2^w := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hw.ne'
  have hm : (Nat.ofDigits (2^w) xs) / (2^w)^i = Nat.ofDigits (2^w) (xs.drop i) :=
    Nat.ofDigits_div_pow_eq_ofDigits_drop i (by positivity) xs hb
  have hp : (Nat.ofDigits (2^w) xs) >>> (w*i) = Nat.ofDigits (2^w) (xs.drop i) := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul]
    exact hm
  rw [← Nat.testBit_shiftRight, hp]
  have hd : 0 < (xs.drop i).length := by simp; omega
  obtain ⟨x, tl, eq⟩ : ∃ x tl, xs.drop i = x::tl := by
    cases e : xs.drop i with
    | nil => simp [e] at hd
    | cons x tl => exact ⟨x,tl,rfl⟩
  rw [eq]
  have mask := Nat.testBit_mod_two_pow (Nat.ofDigits (2^w) (x::tl)) w j
  simp only [hj,decide_true,Bool.true_and] at mask
  rw [← mask,Nat.ofDigits_mod_eq_head!]
  change (x%2^w).testBit j = _
  have he : x = xs[i] := by
    calc
      x = (xs.drop i)[0] := by simp [eq]
      _ = xs[i] := by simp
  rw [he,Nat.testBit_mod_two_pow]
  simp [hj]

private theorem pack_range (b P : ℕ) (f : ℕ→ℕ) :
    Nat.ofDigits b ((List.range P).map f) = ∑ k ∈ Finset.range P, f k*b^k := by
  induction P with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,Nat.ofDigits_append,Finset.sum_range_succ,ih]
    simp [Nat.mul_comm]

abbrev Weights := List (ℕ×ℤ)

def floorValue : Weights → ℕ → ℤ
  | [],_ => 0
  | (d,c)::W,k => c*((k/d:ℕ):ℤ)+floorValue W k

private theorem range_word (P w : ℕ) (f : ℕ→ℤ)
    (hf : ∀ i<P, 0≤(2^w:ℕ)+(f i) ∧ (2^w:ℕ)+(f i)<(2^(w+1):ℕ)) :
    ∀ x ∈ (List.range P).map (fun i => ((2^w:ℕ)+f i).toNat), x<2^(w+1) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have b := hf i (List.mem_range.mp hi)
  exact_mod_cast (Int.toNat_of_nonneg b.1).trans_lt b.2

/-- The mask sets exactly the test bit of each digit of the packed value. -/
def markers (P w : ℕ) : ℕ := geom (2^(w+1)) P * 2^w

def totalAbs : Weights → ℕ
  | [] => 0
  | (_,c)::W => c.natAbs+totalAbs W

theorem abs_floorValue (W : Weights) (k : ℕ) :
    |floorValue W k| ≤ (totalAbs W : ℤ)*(k:ℤ) := by
  induction W with
  | nil => simp [floorValue,totalAbs]
  | cons p W ih =>
    rcases p with ⟨d,c⟩
    have small : ((k/d:ℕ):ℤ) ≤ k := by exact_mod_cast Nat.div_le_self k d
    simp only [floorValue,totalAbs,Int.natCast_add,Int.natCast_natAbs,add_mul]
    apply le_trans (abs_add_le ..)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((k/d:ℕ):ℤ))]
    exact add_le_add (mul_le_mul_of_nonneg_left small (abs_nonneg c)) ih

/-- Force arithmetic to a literal before reusing a packed vector. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k+1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

def withInt {α : Type} (m : ℤ) (f : ℤ → α) : α :=
  match m with
  | .ofNat n => withVal n (fun v => f (.ofNat v))
  | .negSucc n => withVal n (fun v => f (.negSucc v))

theorem withInt_eq {α : Type} (m : ℤ) (f : ℤ → α) : withInt m f = f m := by cases m <;> rfl

/-- Geometric series of a power of two, using only linear-size shifts. -/
def binaryGeom (s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1,n =>
    if n = 0 then 0 else
      let q := n/2
      withVal (binaryGeom s fuel q) fun h =>
      withVal (h+(h <<< (s*q))) fun v =>
      if n%2=0 then v else v+(1 <<< (s*(2*q)))

/-- Packed changes of `⌊k/d⌋` at the points `a+1` through `a+len`. -/
def sliceDelta (s a len d : ℕ) : ℕ :=
  let count := (a+len)/d-a/d
  if count=0 then 0 else
    let first := d-a%d
    binaryGeom (s*d) 20 count <<< (s*first)

def sliceDeltas (s a len : ℕ) : Weights → ℤ → ℤ
  | [],v => v
  | (d,c)::W,v => withVal (sliceDelta s a len d) fun t =>
      withInt (v+c*(t:ℤ)) (sliceDeltas s a len W)

def sliceSigned (s a len : ℕ) (c : ℤ) (W : Weights) : ℤ :=
  withInt (c+floorValue W (a+len)) fun endV =>
  withInt (c+floorValue W a) fun startV =>
  withInt (sliceDeltas s a len W 0) fun D =>
  ((endV <<< (s*len)) - startV - D)/((1 <<< s)-1)

def sliceOK (a len w : ℕ) (c : ℤ) (W : Weights) : Bool :=
  withVal (binaryGeom (w+1) 20 len <<< w) fun M =>
  withVal (((M:ℤ)+sliceSigned (w+1) a len c W).toNat) fun X =>
  X &&& M == M

private theorem binaryGeom_spec (s fuel n : ℕ) (hn : n<2^fuel) :
    binaryGeom s fuel n = ∑ k ∈ Finset.range n, (2^s)^k := by
  induction fuel generalizing n with
  | zero =>
    have e : n=0 := by simpa using hn
    simp [e,binaryGeom]
  | succ fuel ih =>
    by_cases h0 : n=0
    · simp [binaryGeom,h0]
    rw [binaryGeom,if_neg h0,withVal_eq,withVal_eq]
    let q := n/2
    have hq : q < 2^fuel := by
      rw [pow_succ] at hn
      dsimp [q]
      omega
    change (ite (n%2=0) (binaryGeom s fuel q+(binaryGeom s fuel q <<< (s*q)))
      (binaryGeom s fuel q+(binaryGeom s fuel q <<< (s*q))+(1 <<< (s*(2*q))))) = _
    rw [ih q hq]
    simp only [Nat.shiftLeft_eq,pow_mul,one_mul]
    have twice : (∑ k ∈ Finset.range (q+q), (2^s)^k) =
        (∑ k ∈ Finset.range q, (2^s)^k) + (∑ k ∈ Finset.range q, (2^s)^k)*(2^s)^q := by
      rw [Finset.sum_range_add,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add,mul_comm]
    rw [← twice]
    by_cases h : n%2=0
    · rw [if_pos h]
      have eq : q+q=n := by dsimp [q]; omega
      rw [eq]
    · rw [if_neg h]
      have eq : q+q+1=n := by dsimp [q]; omega
      rw [← eq, Finset.sum_range_succ]
      have e : 2*q=q+q := by omega
      rw [←pow_mul,e]

private theorem sliceDelta_spec (s a len d : ℕ) (hLen : len<2^20) (hd : 0<d) :
    sliceDelta s a len d = ∑ i ∈ Finset.range len,
      if d∣a+i+1 then (2^s)^(i+1) else 0 := by
  let count := (a+len)/d-a/d
  let first := d-a%d
  have hfirst : 0<first := Nat.sub_pos_of_lt (Nat.mod_lt _ hd)
  have hcount : count≤len := by
    dsimp [count]
    rw [Nat.add_div hd]
    have half : len/d ≤ len := Nat.div_le_self _ _
    split <;> rename_i h
    · have hpos : 0<len%d := by have := Nat.mod_lt a hd; omega
      have hm := Nat.div_add_mod len d
      have hmul := Nat.le_mul_of_pos_right (len/d) hd
      rw [Nat.mul_comm (len/d) d] at hmul
      omega
    · omega
  have lower : a/d≤(a+len)/d := Nat.div_le_div_right (Nat.le_add_right _ _)
  have atFirst : a+first=(a/d+1)*d := by
    have a1 := Nat.div_add_mod a d
    have a2 := Nat.mod_lt a hd
    dsimp [first]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/d) d]
    omega
  have atTerm (j : ℕ) : a+(first+j*d)=(a/d+1+j)*d := by
    rw [← Nat.add_assoc,atFirst,Nat.add_mul (a/d+1) j d]
  have bounds (j : ℕ) : first+j*d≤len ↔ j<count := by
    have h := Nat.le_div_iff_mul_le (x:=a/d+1+j) (y:=a+len) hd
    rw [← atTerm] at h
    dsimp [count]
    omega
  have bij : (∑ j ∈ Finset.range count, (2^s)^(first+j*d)) =
      ∑ i ∈ (Finset.range len).filter (fun i => d∣a+i+1), (2^s)^(i+1) := by
    refine Finset.sum_bij (fun j _ => first+j*d-1) ?_ ?_ ?_ ?_
    · intro j hj
      have hle := (bounds j).2 (Finset.mem_range.mp hj)
      have ek : first+j*d-1+1=first+j*d := by omega
      rw [Finset.mem_filter,Finset.mem_range]
      refine ⟨by omega,?_⟩
      rw [Nat.add_assoc,ek,atTerm]
      exact dvd_mul_left _ _
    · intro j hj i hi eq
      have mulEq : j*d=i*d := by omega
      exact Nat.eq_of_mul_eq_mul_right hd mulEq
    · intro i hi
      rw [Finset.mem_filter,Finset.mem_range] at hi
      obtain ⟨J,hJ⟩ := hi.2
      rw [Nat.mul_comm d J] at hJ
      have hJ' : a/d<J := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
      let j := J-(a/d+1)
      have hJ'' : a/d+1+j=J := by dsimp [j]; omega
      have val := atTerm j
      rw [hJ'',←hJ] at val
      exact ⟨j,Finset.mem_range.mpr ((bounds j).1 (by omega)),by omega⟩
    · intro j hj
      congr 1
      omega
  rw [← Finset.sum_filter,← bij]
  change (ite (count=0) 0 (binaryGeom (s*d) 20 count <<< (s*first))) = _
  by_cases h0 : count=0
  · simp [h0]
  · rw [if_neg h0,binaryGeom_spec _ _ _ (hcount.trans_lt hLen),Nat.shiftLeft_eq,pow_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add,pow_mul (2:ℕ) s first]
    simp only [←pow_mul]
    rw [show s*d*j=s*(j*d) by ring,mul_comm]

private def stepValue (W : Weights) (k : ℕ) : ℤ :=
  match W with
  | [] => 0
  | (d,c)::W => (if d∣k+1 then c else 0) + stepValue W k

private theorem stepValue_eq (W : Weights) (k : ℕ) :
    floorValue W (k+1) - floorValue W k = stepValue W k := by
  induction W with
  | nil => simp [floorValue,stepValue]
  | cons p W ih =>
    rcases p with ⟨d,c⟩
    simp only [floorValue,stepValue,Nat.succ_div]
    split <;> push_cast <;> linear_combination ih

private theorem sliceDeltas_spec (s a len : ℕ) (hLen : len<2^20) (W : Weights)
    (hW : ∀ p∈W, 0<p.1) (v : ℤ) :
    sliceDeltas s a len W v = v + ∑ i ∈ Finset.range len, stepValue W (a+i)*(2^s)^(i+1) := by
  induction W generalizing v with
  | nil => simp [sliceDeltas,stepValue]
  | cons p W ih =>
    rcases p with ⟨d,c⟩
    rw [sliceDeltas,withVal_eq,withInt_eq,ih (fun q hq => hW q (by simp [hq])),
      sliceDelta_spec s a len d hLen (hW (d,c) (by simp))]
    push_cast
    rw [add_assoc,add_right_inj,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [stepValue]
    split <;> push_cast <;> ring

private theorem difference_sum (b : ℤ) (f : ℕ→ℤ) (n : ℕ) :
    (b-1)*(∑ i ∈ Finset.range n, f i*b^i) =
      f n*b^n-f 0-(∑ i ∈ Finset.range n, (f (i+1)-f i)*b^(i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,pow_succ b n]
    linear_combination ih

private theorem sliceSigned_spec (s a len : ℕ) (hs : 0<s) (hl : len<2^20)
    (W : Weights) (hW : ∀ p∈W, 0<p.1) (c : ℤ) :
    sliceSigned s a len c W = ∑ i ∈ Finset.range len, (c+floorValue W (a+i))*(2^s)^i := by
  simp only [sliceSigned,withInt_eq]
  rw [sliceDeltas_spec s a len hl W hW]
  simp only [zero_add,Int.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,pow_mul]
  have e := difference_sum (2^s) (fun k => c+floorValue W (a+k)) len
  simp only [Nat.add_zero,←Nat.add_assoc,add_sub_add_left_eq_sub,stepValue_eq] at e
  rw [← e]
  have hb : (0:ℤ)<2^s-1 := by
    have ht : (1:ℤ)<2^s := one_lt_pow₀ (by decide : (1:ℤ)<2) hs.ne'
    omega
  push_cast [Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ)≤2) (n:=s))]
  exact Int.mul_ediv_cancel_left _ hb.ne'

/-- The selected high bits certify nonnegativity in all lanes of this slice. -/
theorem slice_nonnegative {P a len w : ℕ} {c : ℤ} {W : Weights}
    (hl : len<2^20) (hend : a+len≤P) (hW : ∀ p∈W, 0<p.1)
    (lim : c.natAbs+totalAbs W*P<2^w) (ok : sliceOK a len w c W = true)
    {k : ℕ} (lo : a≤k) (hi : k<a+len) : 0 ≤ c+floorValue W k := by
  let b := 2^(w+1)
  let f := fun j => c+floorValue W (a+j)
  let word := (List.range len).map (fun j => ((2^w:ℕ)+f j).toNat)
  have hw : 0<w+1 := by omega
  have hb : 1<b := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : w+1≠0)
  have hlim : ∀ j<len, 0≤(2^w:ℕ)+f j ∧ (2^w:ℕ)+f j < (2^(w+1):ℕ) := by
    intro j hj
    have bound := abs_floorValue W (a+j)
    have hle : (a+j:ℕ)≤P := by omega
    have he : |f j| ≤ ((c.natAbs+totalAbs W*P:ℕ):ℤ) := by
      dsimp only [f]
      push_cast
      exact (abs_add_le _ _).trans (add_le_add le_rfl (bound.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity))))
    have ht : ((c.natAbs+totalAbs W*P:ℕ):ℤ)<(2:ℤ)^w := by exact_mod_cast lim
    have bound' := abs_lt.mp (he.trans_lt ht)
    push_cast
    rw [pow_succ]
    change -((2:ℤ)^w) < f j ∧ f j < (2:ℤ)^w at bound'
    omega
  have hword : ((markers len w:ℤ)+ (∑ j ∈ Finset.range len, f j*(b:ℤ)^j)).toNat = Nat.ofDigits b word := by
    have e : (markers len w:ℤ)+(∑ j ∈ Finset.range len, f j*(b:ℤ)^j) = ((Nat.ofDigits b word:ℕ):ℤ) := by
      unfold markers
      change ((geom b len * 2^w:ℕ):ℤ)+_ = _
      unfold word
      rw [geom_spec b len hb, pack_range]
      push_cast
      rw [Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have z : 0 ≤ (2:ℤ)^w+f j := by
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using (hlim j (Finset.mem_range.mp hj)).1
      rw [Int.toNat_of_nonneg z]
      ring
    rw [e,Int.toNat_natCast]
  have markerWord : markers len w = Nat.ofDigits b ((List.range len).map (fun _ => 2^w)) := by
    rw [markers,pack_range]
    change geom b len*2^w = _
    rw [geom_spec b len hb,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros; ring
  have hmask : ∀ x ∈ (List.range len).map (fun _ => 2^w), x<2^(w+1) := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rw [pow_succ]
    have hp : (0:ℕ)<2^w := by positivity
    omega
  let i := k-a
  have ix0 : i<len := by dsimp [i]; omega
  have htest : (markers len w).testBit ((w+1)*i+w) = true := by
    rw [markerWord,slot_ofDigits hw hmask (by simpa using ix0) (Nat.lt_succ_self w)]
    simp [Nat.testBit_two_pow]
  have hmarker : binaryGeom (w+1) 20 len <<< w = markers len w := by
    rw [Nat.shiftLeft_eq,binaryGeom_spec _ _ _ hl, markers,geom_spec _ _ hb]
  simp only [sliceOK,withVal_eq,hmarker,sliceSigned_spec _ _ _ hw hl W hW c] at ok
  change ((markers len w:ℤ)+(∑ j ∈ Finset.range len, f j*(b:ℤ)^j)).toNat &&& markers len w == markers len w at ok
  rw [hword, beq_iff_eq] at ok
  have htest' := congrArg (fun x : ℕ => x.testBit ((w+1)*i+w)) ok
  simp only [Nat.testBit_and,htest,Bool.and_true] at htest'
  have ix : i<word.length := by simpa [word] using ix0
  have zz : ∀ x∈word, x<2^(w+1) := range_word len w f hlim
  rw [slot_ofDigits hw zz ix (by omega)] at htest'
  have good := Nat.ge_two_pow_of_testBit htest'
  have eq : word[i] = ((2^w:ℕ)+ f i).toNat := by simp [word]
  rw [eq] at good
  have good' : (2^w:ℕ) ≤ (((2^w:ℕ)+f i).toNat : ℤ) := by exact_mod_cast good
  rw [Int.toNat_of_nonneg (hlim i ix0).1] at good'
  have ei : a+i=k := by dsimp [i]; omega
  have hf : 0 ≤ f i := by omega
  simpa only [f,ei] using hf

end PackedFloor

namespace A396456Interval
open Real Finset A357741Chebyshev

structure LogEntry where
  d : ℕ
  c : ℤ
  e2 : ℕ
  e3 : ℕ
  e5 : ℕ
  e7 : ℕ
  e11 : ℕ
  e13 : ℕ

def asWeight (e : LogEntry) : ℕ×ℤ := (e.d,e.c)

def valid (e : LogEntry) : Bool :=
  decide (e.d=2^e.e2*3^e.e3*5^e.e5*7^e.e7*11^e.e11*13^e.e13)

theorem logEntry (e : LogEntry) (h : valid e = true) :
    Real.log (e.d:ℝ) = e.e2*Real.log 2+e.e3*Real.log 3+e.e5*Real.log 5+
      e.e7*Real.log 7+e.e11*Real.log 11+e.e13*Real.log 13 := by
  have t := of_decide_eq_true h
  rw [t]
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]

def logCoeff (ex : LogEntry → ℕ) : List LogEntry → ℚ
  | [] => 0
  | e::es => - (e.c:ℚ)*ex e/e.d+logCoeff ex es

theorem KW_expand (E : List LogEntry) (ok : E.all valid = true) :
    KW (E.map asWeight) = (logCoeff LogEntry.e2 E:ℝ)*Real.log 2+
      (logCoeff LogEntry.e3 E:ℝ)*Real.log 3+(logCoeff LogEntry.e5 E:ℝ)*Real.log 5+
      (logCoeff LogEntry.e7 E:ℝ)*Real.log 7+(logCoeff LogEntry.e11 E:ℝ)*Real.log 11+
      (logCoeff LogEntry.e13 E:ℝ)*Real.log 13 := by
  induction E with
  | nil => simp [KW,logCoeff]
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [List.map_cons,KW,asWeight,ih ok.2,logCoeff]
    rw [logEntry e ok.1]
    push_cast
    ring

theorem absW_eq (W : Weights) : absW W = (PackedFloor.totalAbs W : ℝ) := by
  induction W with
  | nil => simp [absW,PackedFloor.totalAbs]
  | cons p W ih =>
    rcases p with ⟨d,c⟩
    simp only [absW,PackedFloor.totalAbs,ih,Nat.cast_add]
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

theorem floor_eq (W : Weights) (k : ℕ) : PackedFloor.floorValue W k = fW W k := by
  induction W with
  | nil => rfl
  | cons p W ih => rcases p with ⟨d,c⟩; simp [PackedFloor.floorValue,fW,ih]

def negWeights (W : Weights) : Weights := W.map (fun p => (p.1,-p.2))

theorem floor_neg (W : Weights) (k : ℕ) : fW (negWeights W) k = -fW W k := by
  induction W with
  | nil => simp [negWeights,fW]
  | cons p W ih =>
    simp only [negWeights,List.map_cons, fW,neg_mul] at ih ⊢
    rw [ih]
    ring


end A396456Interval

namespace A396456Interval
open A357741Chebyshev

def P : ℕ := 720720

theorem log2_small : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
theorem log2_large : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log3_small : (549306123/500000000 : ℝ) ≤ Real.log 3 := by
  have h := (log_pow_ratio 3 53 84 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log3_large : Real.log 3 ≤ (274653083/250000000 : ℝ) := by
  have h := (log_pow_ratio 3 53 84 (by decide)).2
  norm_num at h
  linarith [log2_large]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log5_small : (1609437751/1000000000 : ℝ) ≤ Real.log 5 := by
  have h := (log_pow_ratio 5 59 137 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log5_large : Real.log 5 ≤ (1609438073/1000000000 : ℝ) := by
  have h := (log_pow_ratio 5 59 137 (by decide)).2
  norm_num at h
  linarith [log2_large]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log7_small : (972954717/500000000 : ℝ) ≤ Real.log 7 := by
  have h := (log_pow_ratio 7 26 73 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log7_large : Real.log 7 ≤ (1945910861/1000000000 : ℝ) := by
  have h := (log_pow_ratio 7 26 73 (by decide)).2
  norm_num at h
  linarith [log2_large]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log11_small : (74934227/31250000 : ℝ) ≤ Real.log 11 := by
  have h := (log_pow_ratio 11 37 128 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log11_large : Real.log 11 ≤ (1198947641/500000000 : ℝ) := by
  have h := (log_pow_ratio 11 37 128 (by decide)).2
  norm_num at h
  linarith [log2_large]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log13_small : (2564948891/1000000000 : ℝ) ≤ Real.log 13 := by
  have h := (log_pow_ratio 13 10 37 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log13_large : Real.log 13 ≤ (102597993/40000000 : ℝ) := by
  have h := (log_pow_ratio 13 10 37 (by decide)).2
  norm_num at h
  linarith [log2_large]
def entriesL : List LogEntry := [
  ⟨1,16777216,0,0,0,0,0,0⟩,
  ⟨2,-16777216,1,0,0,0,0,0⟩,
  ⟨3,-16777216,0,1,0,0,0,0⟩,
  ⟨5,-16777216,0,0,1,0,0,0⟩,
  ⟨6,16777216,1,1,0,0,0,0⟩,
  ⟨7,-16777216,0,0,0,1,0,0⟩,
  ⟨10,16777216,1,0,1,0,0,0⟩,
  ⟨11,-16777216,0,0,0,0,1,0⟩,
  ⟨13,-16777216,0,0,0,0,0,1⟩,
  ⟨14,16777216,1,0,0,1,0,0⟩,
  ⟨15,16777216,0,1,1,0,0,0⟩,
  ⟨16,-16777216,4,0,0,0,0,0⟩,
  ⟨18,-16777216,1,2,0,0,0,0⟩,
  ⟨21,16777216,0,1,0,1,0,0⟩,
  ⟨26,16777216,1,0,0,0,0,1⟩,
  ⟨28,-16777216,2,0,0,1,0,0⟩,
  ⟨30,-33554432,1,1,1,0,0,0⟩,
  ⟨33,33554432,0,1,0,0,1,0⟩,
  ⟨35,16777216,0,0,1,1,0,0⟩,
  ⟨39,16777216,0,1,0,0,0,1⟩,
  ⟨40,-16777216,3,0,1,0,0,0⟩,
  ⟨42,-33554432,1,1,0,1,0,0⟩,
  ⟨44,16777216,2,0,0,0,1,0⟩,
  ⟨45,-16777216,0,2,1,0,0,0⟩,
  ⟨48,16777216,4,1,0,0,0,0⟩,
  ⟨52,-16777216,2,0,0,0,0,1⟩,
  ⟨55,33554432,0,0,1,0,1,0⟩,
  ⟨65,33554432,0,0,1,0,0,1⟩,
  ⟨66,-33554432,1,1,0,0,1,0⟩,
  ⟨70,-33554432,1,0,1,1,0,0⟩,
  ⟨77,16777216,0,0,0,1,1,0⟩,
  ⟨78,-33554432,1,1,0,0,0,1⟩,
  ⟨80,16777216,4,0,1,0,0,0⟩,
  ⟨84,33554432,2,1,0,1,0,0⟩,
  ⟨88,-16777216,3,0,0,0,1,0⟩,
  ⟨90,33554432,1,2,1,0,0,0⟩,
  ⟨91,16777216,0,0,0,1,0,1⟩,
  ⟨99,-50331648,0,2,0,0,1,0⟩,
  ⟨104,16777216,3,0,0,0,0,1⟩,
  ⟨105,-33554432,0,1,1,1,0,0⟩,
  ⟨110,-16777216,1,0,1,0,1,0⟩,
  ⟨112,16777216,4,0,0,1,0,0⟩,
  ⟨120,33554432,3,1,1,0,0,0⟩,
  ⟨126,16777216,1,2,0,1,0,0⟩,
  ⟨130,-33554432,1,0,1,0,0,1⟩,
  ⟨132,-16777216,2,1,0,0,1,0⟩,
  ⟨140,33554432,2,0,1,1,0,0⟩,
  ⟨143,16777216,0,0,0,0,1,1⟩,
  ⟨156,16777216,2,1,0,0,0,1⟩,
  ⟨165,-50331648,0,1,1,0,1,0⟩,
  ⟨168,-16777216,3,1,0,1,0,0⟩,
  ⟨176,16777216,4,0,0,0,1,0⟩,
  ⟨180,-237369,2,2,1,0,0,0⟩,
  ⟨182,-50094279,1,0,0,1,0,1⟩,
  ⟨195,-33554432,0,1,1,0,0,1⟩,
  ⟨198,67108864,1,2,0,0,1,0⟩,
  ⟨208,23931650,4,0,0,0,0,1⟩,
  ⟨210,76731646,1,1,1,1,0,0⟩,
  ⟨220,-16777216,2,0,1,0,1,0⟩,
  ⟨231,-50331648,0,1,0,1,1,0⟩,
  ⟨234,16777216,1,2,0,0,0,1⟩,
  ⟨240,-33554432,4,1,1,0,0,0⟩,
  ⟨264,16777216,3,1,0,0,1,0⟩,
  ⟨273,-33554432,0,1,0,1,0,1⟩,
  ⟨280,-16777216,3,0,1,1,0,0⟩,
  ⟨286,-16777216,1,0,0,0,1,1⟩,
  ⟨308,24721765,2,0,0,1,1,0⟩,
  ⟨312,9622782,3,1,0,0,0,1⟩,
  ⟨315,32764317,0,2,1,1,0,0⟩,
  ⟨330,43177214,1,1,1,0,1,0⟩,
  ⟨336,-26399998,4,1,0,1,0,0⟩,
  ⟨360,-33317063,3,2,1,0,0,0⟩,
  ⟨364,50094279,2,0,0,1,0,1⟩,
  ⟨385,-50331648,0,0,1,1,1,0⟩,
  ⟨390,50331648,1,1,1,0,0,1⟩,
  ⟨396,16777216,2,2,0,0,1,0⟩,
  ⟨420,-50331648,2,1,1,1,0,0⟩,
  ⟨429,-83886080,0,1,0,0,1,1⟩,
  ⟨440,16777216,3,0,1,0,1,0⟩,
  ⟨455,-50331648,0,0,1,1,0,1⟩,
  ⟨462,50331648,1,1,0,1,1,0⟩,
  ⟨468,16777216,2,2,0,0,0,1⟩,
  ⟨495,50331648,0,2,1,0,1,0⟩,
  ⟨504,16777216,3,2,0,1,0,0⟩,
  ⟨520,33554432,3,0,1,0,0,1⟩,
  ⟨528,-16777216,4,1,0,0,1,0⟩,
  ⟨546,83886080,1,1,0,1,0,1⟩,
  ⟨560,-16777216,4,0,1,1,0,0⟩,
  ⟨572,-8023525,2,0,0,0,1,1⟩,
  ⟨585,-42308123,0,2,1,0,0,1⟩,
  ⟨616,-29894112,3,0,0,1,1,0⟩,
  ⟨624,-61936517,4,1,0,0,0,1⟩,
  ⟨630,-59164315,1,2,1,1,0,0⟩,
  ⟨660,23931650,2,1,1,0,1,0⟩,
  ⟨693,93508862,0,2,0,1,1,0⟩,
  ⟨715,-50331648,0,0,1,0,1,1⟩,
  ⟨720,33554432,4,2,1,0,0,0⟩,
  ⟨728,-16777216,3,0,0,1,0,1⟩,
  ⟨770,33554432,1,0,1,1,1,0⟩,
  ⟨780,7391802,2,1,1,0,0,1⟩,
  ⟨792,-7391802,3,2,0,0,1,0⟩,
  ⟨819,-40708866,0,2,0,1,0,1⟩,
  ⟨840,-9622782,3,1,1,1,0,0⟩,
  ⟨858,83886080,1,1,0,0,1,1⟩,
  ⟨880,16777216,4,0,1,0,1,0⟩,
  ⟨910,100663296,1,0,1,1,0,1⟩,
  ⟨924,-24721765,2,1,0,1,1,0⟩,
  ⟨936,-59954430,3,2,0,0,0,1⟩,
  ⟨990,-59954430,1,2,1,0,1,0⟩,
  ⟨1001,-39918751,0,0,0,1,1,1⟩,
  ⟨1008,-16777216,4,2,0,1,0,0⟩,
  ⟨1040,-50331648,4,0,1,0,0,1⟩,
  ⟨1092,-83886080,2,1,0,1,0,1⟩,
  ⟨1144,49191350,3,0,0,0,1,1⟩,
  ⟨1155,109827118,0,1,1,1,1,0⟩,
  ⟨1170,42308123,1,2,1,0,0,1⟩,
  ⟨1232,-28382085,4,0,0,1,1,0⟩,
  ⟨1260,-4934979,2,2,1,1,0,0⟩,
  ⟨1287,117203143,0,2,0,0,1,1⟩,
  ⟨1320,-16311191,3,1,1,0,1,0⟩,
  ⟨1365,93042837,0,1,1,1,0,1⟩,
  ⟨1386,-110286078,1,2,0,1,1,0⟩,
  ⟨1456,-33554432,4,0,0,1,0,1⟩,
  ⟨1540,-58276197,2,0,1,1,1,0⟩,
  ⟨1560,-100110549,3,1,1,0,0,1⟩,
  ⟨1584,-42702477,4,2,0,0,1,0⟩,
  ⟨1638,40471497,1,2,0,1,0,1⟩,
  ⟨1680,42939846,4,1,1,1,0,0⟩,
  ⟨1716,33791801,2,1,0,0,1,1⟩,
  ⟨1820,-40368527,2,0,1,1,0,1⟩,
  ⟨1848,29316405,3,1,0,1,1,0⟩,
  ⟨1872,62173885,4,2,0,0,0,1⟩,
  ⟨1980,30661837,2,2,1,0,1,0⟩,
  ⟨2002,-5051954,1,0,0,1,1,1⟩,
  ⟨2145,99873181,0,1,1,0,1,1⟩,
  ⟨2184,24721765,3,1,0,1,0,1⟩,
  ⟨2288,-115431123,4,0,0,0,1,1⟩,
  ⟨2310,-62614568,1,1,1,1,1,0⟩,
  ⟨2340,-56835332,2,2,1,0,0,1⟩,
  ⟨2520,68043693,3,2,1,1,0,0⟩,
  ⟨2574,-52661693,1,2,0,0,1,1⟩,
  ⟨2640,3634908,4,1,1,0,1,0⟩,
  ⟨2730,-193390755,1,1,1,1,0,1⟩,
  ⟨2772,-43729961,2,2,0,1,1,0⟩,
  ⟨2860,109476936,2,0,1,0,1,1⟩,
  ⟨3003,199667386,0,1,0,1,1,1⟩,
  ⟨3080,110786934,3,0,1,1,1,0⟩,
  ⟨3120,152186915,4,1,1,0,0,1⟩,
  ⟨3276,-16554441,2,2,0,1,0,1⟩,
  ⟨3432,-246034180,3,1,0,0,1,1⟩,
  ⟨3465,-124980174,0,2,1,1,1,0⟩,
  ⟨3640,-2808687,3,0,1,1,0,1⟩,
  ⟨3696,69917551,4,1,0,1,1,0⟩,
  ⟨3960,-71836728,3,2,1,0,1,0⟩,
  ⟨4004,-22059184,2,0,0,1,1,1⟩,
  ⟨4095,74650347,0,2,1,1,0,1⟩,
  ⟨4290,-10814753,1,1,1,0,1,1⟩,
  ⟨4368,30060318,4,1,0,1,0,1⟩,
  ⟨4620,1440865,2,1,1,1,1,0⟩,
  ⟨4680,167121411,3,2,1,0,0,1⟩,
  ⟨5005,110135188,0,0,1,1,1,1⟩,
  ⟨5040,-77180211,4,2,1,1,0,0⟩,
  ⟨5148,-89519611,2,2,0,0,1,1⟩,
  ⟨5460,128907365,2,1,1,1,0,1⟩,
  ⟨5544,34922255,3,2,0,1,1,0⟩,
  ⟨5720,-87338777,3,0,1,0,1,1⟩,
  ⟨6006,-212420132,1,1,0,1,1,1⟩,
  ⟨6160,-106423729,4,0,1,1,1,0⟩,
  ⟨6435,-31402428,0,2,1,0,1,1⟩,
  ⟨6552,-81631794,3,2,0,1,0,1⟩,
  ⟨6864,294844608,4,1,0,0,1,1⟩,
  ⟨6930,110603584,1,2,1,1,1,0⟩,
  ⟨7280,55742111,4,0,1,1,0,1⟩,
  ⟨7920,75162768,4,2,1,0,1,0⟩,
  ⟨8008,37583769,3,0,0,1,1,1⟩,
  ⟨8190,-8742756,1,2,1,1,0,1⟩,
  ⟨8580,-106642042,2,1,1,0,1,1⟩,
  ⟨9009,-141239482,0,2,0,1,1,1⟩,
  ⟨9240,-101052470,3,1,1,1,1,0⟩,
  ⟨9360,-167847357,4,2,1,0,0,1⟩,
  ⟨10010,84118049,1,0,1,1,1,1⟩,
  ⟨10296,126712871,3,2,0,0,1,1⟩,
  ⟨10920,170379491,3,1,1,1,0,1⟩,
  ⟨11088,-27812945,4,2,0,1,1,0⟩,
  ⟨11440,33272345,4,0,1,0,1,1⟩,
  ⟨12012,12188718,2,1,0,1,1,1⟩,
  ⟨12870,-128561768,1,2,1,0,1,1⟩,
  ⟨13104,72486851,4,2,0,1,0,1⟩,
  ⟨13860,7825898,2,2,1,1,1,0⟩,
  ⟨15015,-520644915,0,1,1,1,1,1⟩,
  ⟨16016,173072313,4,0,0,1,1,1⟩,
  ⟨16380,-3057625,2,2,1,1,0,1⟩,
  ⟨17160,347319993,3,1,1,0,1,1⟩,
  ⟨18018,157997219,1,2,0,1,1,1⟩,
  ⟨18480,155883924,4,1,1,1,1,0⟩,
  ⟨20020,-227794394,2,0,1,1,1,1⟩,
  ⟨20592,-62436185,4,2,0,0,1,1⟩,
  ⟨21840,-408822111,4,1,1,1,0,1⟩,
  ⟨24024,135742406,3,1,0,1,1,1⟩,
  ⟨25740,296143487,2,2,1,0,1,1⟩,
  ⟨27720,-66117128,3,2,1,1,1,0⟩,
  ⟨30030,354272728,1,1,1,1,1,1⟩,
  ⟨32760,-298989181,3,2,1,1,0,1⟩,
  ⟨34320,-406975139,4,1,1,0,1,1⟩,
  ⟨36036,-2384858,2,2,0,1,1,1⟩,
  ⟨40040,181385342,3,0,1,1,1,1⟩,
  ⟨45045,552524785,0,2,1,1,1,1⟩,
  ⟨48048,-261481577,4,1,0,1,1,1⟩,
  ⟨51480,-279751307,3,2,1,0,1,1⟩,
  ⟨55440,-205210049,4,2,1,1,1,0⟩,
  ⟨60060,419428800,2,1,1,1,1,1⟩,
  ⟨65520,352975679,4,2,1,1,0,1⟩,
  ⟨72072,102988063,3,2,0,1,1,1⟩,
  ⟨80080,-120913960,4,0,1,1,1,1⟩,
  ⟨90090,-439419110,1,2,1,1,1,1⟩,
  ⟨102960,539514330,4,2,1,0,1,1⟩,
  ⟨120120,-329239292,3,1,1,1,1,1⟩,
  ⟨144144,37585055,4,2,0,1,1,1⟩,
  ⟨180180,156481726,2,2,1,1,1,1⟩,
  ⟨240240,266537057,4,1,1,1,1,1⟩,
  ⟨360360,92158430,3,2,1,1,1,1⟩,
  ⟨720720,659612785,4,2,1,1,1,1⟩]

def WL : Weights := entriesL.map asWeight

def QL : ℕ := 16777217

def RL : Runs := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def entriesLOK : entriesL.all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def pairsLOK : ∀ p∈WL, 0<p.1 ∧ p.1∣P := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def meanLOK : fW WL P = 0 := by decide +kernel

theorem posL : ∀ p∈WL, 1≤p.1 := fun p hp => (pairsLOK p hp).1

theorem pos0L : ∀ p∈WL, 0<p.1 := posL

theorem divL : ∀ p∈WL, p.1∣P := fun p hp => (pairsLOK p hp).2

theorem runsLOK : ∀ r∈RL, 1≤r.1 ∧ r.1≤r.2.1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def absLExact : PackedFloor.totalAbs WL = 18066240568 := by decide +kernel

theorem absL : absW WL = 18066240568 := by rw [absW_eq,absLExact]; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def insideL : ∀ p∈negWeights WL, 0<p.1 ∧ p.1∣P := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def sizeL : QL+PackedFloor.totalAbs (negWeights WL)*P<2^54 := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL00 : PackedFloor.sliceOK 0 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL01 : PackedFloor.sliceOK 45045 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL02 : PackedFloor.sliceOK 90090 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL03 : PackedFloor.sliceOK 135135 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL04 : PackedFloor.sliceOK 180180 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL05 : PackedFloor.sliceOK 225225 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL06 : PackedFloor.sliceOK 270270 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL07 : PackedFloor.sliceOK 315315 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL08 : PackedFloor.sliceOK 360360 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL09 : PackedFloor.sliceOK 405405 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL10 : PackedFloor.sliceOK 450450 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL11 : PackedFloor.sliceOK 495495 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL12 : PackedFloor.sliceOK 540540 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL13 : PackedFloor.sliceOK 585585 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL14 : PackedFloor.sliceOK 630630 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL15 : PackedFloor.sliceOK 675675 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

theorem allL :
    ∀ k<P, 0 ≤ (QL:ℤ)+PackedFloor.floorValue (negWeights WL) k := by
  intro k hk
  change k<720720 at hk
  by_cases hb0 : k<45045
  · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
      (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL00 (by omega) hb0
  · by_cases hb1 : k<90090
    · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
        (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL01 (by omega) hb1
    · by_cases hb2 : k<135135
      · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
          (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL02 (by omega) hb2
      · by_cases hb3 : k<180180
        · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
            (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL03 (by omega) hb3
        · by_cases hb4 : k<225225
          · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
              (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL04 (by omega) hb4
          · by_cases hb5 : k<270270
            · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL05 (by omega) hb5
            · by_cases hb6 : k<315315
              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                  (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL06 (by omega) hb6
              · by_cases hb7 : k<360360
                · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                    (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL07 (by omega) hb7
                · by_cases hb8 : k<405405
                  · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                      (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL08 (by omega) hb8
                  · by_cases hb9 : k<450450
                    · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                        (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL09 (by omega) hb9
                    · by_cases hb10 : k<495495
                      · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                          (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL10 (by omega) hb10
                      · by_cases hb11 : k<540540
                        · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                            (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL11 (by omega) hb11
                        · by_cases hb12 : k<585585
                          · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                              (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL12 (by omega) hb12
                          · by_cases hb13 : k<630630
                            · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL13 (by omega) hb13
                            · by_cases hb14 : k<675675
                              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                  (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL14 (by omega) hb14
                              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                    (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL15 (by omega) hk

theorem pointL : ∀ k, 1≤k → fW WL k + hR RL k ≤ QL := by
  have h (k : ℕ) (hk : k<P) : fW WL k≤QL := by
    have g := allL k hk
    simp only [floor_eq,floor_neg] at g
    omega
  exact lower_pt WL RL QL P 1 (by decide) divL meanLOK (by decide) (by decide) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL2 : logCoeff LogEntry.e2 entriesL = (980866684433/120120 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL3 : logCoeff LogEntry.e3 entriesL = (293138204407/80080 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL5 : logCoeff LogEntry.e5 entriesL = (87310735367/72072 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL7 : logCoeff LogEntry.e7 entriesL = (22777629749/20592 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL11 : logCoeff LogEntry.e11 entriesL = (12136128929/21840 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL13 : logCoeff LogEntry.e13 entriesL = (24842919719/55440 : ℚ) := by decide +kernel

theorem KWLbound : (203319921928987/12500000) ≤ KW WL := by
  rw [WL, KW_expand entriesL entriesLOK, coeffL2, coeffL3, coeffL5, coeffL7, coeffL11, coeffL13]
  push_cast
  linarith [log2_small,log2_large, log3_small,log3_large, log5_small,log5_large, log7_small,log7_large, log11_small,log11_large, log13_small,log13_large]
def entriesU : List LogEntry := [
  ⟨1,16777216,0,0,0,0,0,0⟩,
  ⟨2,-16777215,1,0,0,0,0,0⟩,
  ⟨3,-16777216,0,1,0,0,0,0⟩,
  ⟨4,1,2,0,0,0,0,0⟩,
  ⟨5,-16777216,0,0,1,0,0,0⟩,
  ⟨6,16777216,1,1,0,0,0,0⟩,
  ⟨7,-16777216,0,0,0,1,0,0⟩,
  ⟨8,1,3,0,0,0,0,0⟩,
  ⟨10,16777216,1,0,1,0,0,0⟩,
  ⟨11,-16777216,0,0,0,0,1,0⟩,
  ⟨13,-16777216,0,0,0,0,0,1⟩,
  ⟨14,16777216,1,0,0,1,0,0⟩,
  ⟨15,16777216,0,1,1,0,0,0⟩,
  ⟨16,1,4,0,0,0,0,0⟩,
  ⟨18,-16523048,1,2,0,0,0,0⟩,
  ⟨20,-16777216,2,0,1,0,0,0⟩,
  ⟨21,16777216,0,1,0,1,0,0⟩,
  ⟨22,16777216,1,0,0,0,1,0⟩,
  ⟨24,-16777216,3,1,0,0,0,0⟩,
  ⟨26,16777216,1,0,0,0,0,1⟩,
  ⟨30,-33554432,1,1,1,0,0,0⟩,
  ⟨35,16777216,0,0,1,1,0,0⟩,
  ⟨36,16523048,2,2,0,0,0,0⟩,
  ⟨40,16777216,3,0,1,0,0,0⟩,
  ⟨42,-33554432,1,1,0,1,0,0⟩,
  ⟨44,-16777216,2,0,0,0,1,0⟩,
  ⟨48,2,4,1,0,0,0,0⟩,
  ⟨55,16523048,0,0,1,0,1,0⟩,
  ⟨60,16777216,2,1,1,0,0,0⟩,
  ⟨63,-16777216,0,2,0,1,0,0⟩,
  ⟨65,16777216,0,0,1,0,0,1⟩,
  ⟨70,-33554432,1,0,1,1,0,0⟩,
  ⟨80,-16777216,4,0,1,0,0,0⟩,
  ⟨88,16777216,3,0,0,0,1,0⟩,
  ⟨90,16523048,1,2,1,0,0,0⟩,
  ⟨91,16777216,0,0,0,1,0,1⟩,
  ⟨99,16777216,0,2,0,0,1,0⟩,
  ⟨104,-33300264,3,0,0,0,0,1⟩,
  ⟨105,-17031384,0,1,1,1,0,0⟩,
  ⟨110,-34571102,1,0,1,0,1,0⟩,
  ⟨112,-15506378,4,0,0,1,0,0⟩,
  ⟨117,16777216,0,2,0,0,0,1⟩,
  ⟨126,49823313,1,2,0,1,0,0⟩,
  ⟨130,-33554432,1,0,1,0,0,1⟩,
  ⟨143,23301546,0,0,0,0,1,1⟩,
  ⟨144,10252888,4,2,0,0,0,0⟩,
  ⟨154,-16014713,1,0,0,1,1,0⟩,
  ⟨156,15760546,2,1,0,0,0,1⟩,
  ⟨165,-16523048,0,1,1,0,1,0⟩,
  ⟨168,16777216,3,1,0,1,0,0⟩,
  ⟨176,-16777216,4,0,0,0,1,0⟩,
  ⟨180,-16523048,2,2,1,0,0,0⟩,
  ⟨182,-16777216,1,0,0,1,0,1⟩,
  ⟨195,-16777216,0,1,1,0,0,1⟩,
  ⟨198,-17031384,1,2,0,0,1,0⟩,
  ⟨208,23047378,4,0,0,0,0,1⟩,
  ⟨210,60838702,1,1,1,1,0,0⟩,
  ⟨220,51602486,2,0,1,0,1,0⟩,
  ⟨231,-18048054,0,1,0,1,1,0⟩,
  ⟨234,-17031384,1,2,0,0,0,1⟩,
  ⟨240,16777216,4,1,1,0,0,0⟩,
  ⟨252,-49823313,2,2,0,1,0,0⟩,
  ⟨260,16777216,2,0,1,0,0,1⟩,
  ⟨273,-16523048,0,1,0,1,0,1⟩,
  ⟨286,-33808600,1,0,0,0,1,1⟩,
  ⟨308,16014713,2,0,0,1,1,0⟩,
  ⟨312,17793886,3,1,0,0,0,1⟩,
  ⟨330,45840589,1,1,1,0,1,0⟩,
  ⟨336,20759940,4,1,0,1,0,0⟩,
  ⟨360,-1016670,3,2,1,0,0,0⟩,
  ⟨364,-15760546,2,0,0,1,0,1⟩,
  ⟨385,-33046097,0,0,1,1,1,0⟩,
  ⟨390,33554432,1,1,1,0,0,1⟩,
  ⟨396,10252886,2,2,0,0,1,0⟩,
  ⟨420,-10252886,2,1,1,1,0,0⟩,
  ⟨429,-6524330,0,1,0,0,1,1⟩,
  ⟨440,-77361750,3,0,1,0,1,0⟩,
  ⟨455,-1270838,0,0,1,1,0,1⟩,
  ⟨462,34062767,1,1,0,1,1,0⟩,
  ⟨468,-15760546,2,2,0,0,0,1⟩,
  ⟨495,-33554432,0,2,1,0,1,0⟩,
  ⟨504,33554432,3,2,0,1,0,0⟩,
  ⟨520,33300264,3,0,1,0,0,1⟩,
  ⟨528,16777216,4,1,0,0,1,0⟩,
  ⟨546,37254520,1,1,0,1,0,1⟩,
  ⟨560,46123225,4,0,1,1,0,0⟩,
  ⟨572,17031384,2,0,0,0,1,1⟩,
  ⟨616,-50077480,3,0,0,1,1,0⟩,
  ⟨624,-23301546,4,1,0,0,0,1⟩,
  ⟨630,-43298983,1,2,1,1,0,0⟩,
  ⟨660,-63126140,2,1,1,0,1,0⟩,
  ⟨693,12794492,0,2,0,1,1,0⟩,
  ⟨715,-39824594,0,0,1,0,1,1⟩,
  ⟨720,-9236216,4,2,1,0,0,0⟩,
  ⟨728,82615242,3,0,0,1,0,1⟩,
  ⟨770,67108864,1,0,1,1,1,0⟩,
  ⟨780,-17285551,2,1,1,0,0,1⟩,
  ⟨792,-9998719,3,2,0,0,1,0⟩,
  ⟨819,16523048,0,2,0,1,0,1⟩,
  ⟨840,-23555713,3,1,1,1,0,0⟩,
  ⟨858,-26775935,1,1,0,0,1,1⟩,
  ⟨880,60584534,4,0,1,0,1,0⟩,
  ⟨910,9507502,1,0,1,1,0,1⟩,
  ⟨924,-8490832,2,1,0,1,1,0⟩,
  ⟨936,32537762,3,2,0,0,0,1⟩,
  ⟨990,22539113,1,2,1,0,1,0⟩,
  ⟨1001,-40078762,0,0,0,1,1,1⟩,
  ⟨1008,-49060880,4,2,0,1,0,0⟩,
  ⟨1040,-50077480,4,0,1,0,0,1⟩,
  ⟨1092,-54285903,2,1,0,1,0,1⟩,
  ⟨1144,-20618128,3,0,0,0,1,1⟩,
  ⟨1155,24318216,0,1,1,1,1,0⟩,
  ⟨1170,8049335,1,2,1,0,0,1⟩,
  ⟨1232,65583859,4,0,0,1,1,0⟩,
  ⟨1260,26521767,2,2,1,1,0,0⟩,
  ⟨1287,-33554432,0,2,0,0,1,1⟩,
  ⟨1320,111678615,3,1,1,0,1,0⟩,
  ⟨1365,1270838,0,1,1,1,0,1⟩,
  ⟨1386,4745227,1,2,0,1,1,0⟩,
  ⟨1430,51602486,1,0,1,0,1,1⟩,
  ⟨1456,-18048054,4,0,0,1,0,1⟩,
  ⟨1540,-106047250,2,0,1,1,1,0⟩,
  ⟨1560,-62233245,3,1,1,0,0,1⟩,
  ⟨1584,17031384,4,2,0,0,1,0⟩,
  ⟨1638,-63687431,1,2,0,1,0,1⟩,
  ⟨1680,-44852457,4,1,1,1,0,0⟩,
  ⟨1716,42447695,2,1,0,0,1,1⟩,
  ⟨1820,57601362,2,0,1,1,0,1⟩,
  ⟨1848,25776383,3,1,0,1,1,0⟩,
  ⟨1872,-1270838,4,2,0,0,0,1⟩,
  ⟨1980,18047984,2,2,1,0,1,0⟩,
  ⟨2002,83377745,1,0,0,1,1,1⟩,
  ⟨2145,-10506984,0,1,1,0,1,1⟩,
  ⟨2184,27030102,3,1,0,1,0,1⟩,
  ⟨2288,603642,4,0,0,0,1,1⟩,
  ⟨2310,-96013376,1,1,1,1,1,0⟩,
  ⟨2340,-24064048,2,2,1,0,0,1⟩,
  ⟨2520,60584534,3,2,1,1,0,0⟩,
  ⟨2574,92443681,1,2,0,0,1,1⟩,
  ⟨2640,-144724712,4,1,1,0,1,0⟩,
  ⟨2730,-102093064,1,1,1,1,0,1⟩,
  ⟨2772,-34045648,2,2,0,1,1,0⟩,
  ⟨2860,-65696284,2,0,1,0,1,1⟩,
  ⟨3003,77515712,0,1,0,1,1,1⟩,
  ⟨3080,151496828,3,0,1,1,1,0⟩,
  ⟨3120,51454975,4,1,1,0,0,1⟩,
  ⟨3276,123763630,2,2,0,1,0,1⟩,
  ⟨3432,17318587,3,1,0,0,1,1⟩,
  ⟨3465,592554,0,2,1,1,1,0⟩,
  ⟨3640,-222848965,3,0,1,1,0,1⟩,
  ⟨3696,-58014460,4,1,0,1,1,0⟩,
  ⟨3960,-14827763,3,2,1,0,1,0⟩,
  ⟨4004,-110674028,2,0,0,1,1,1⟩,
  ⟨4095,-2219937,0,2,1,1,0,1⟩,
  ⟨4290,78040226,1,1,1,0,1,1⟩,
  ⟨4368,-36803122,4,1,0,1,0,1⟩,
  ⟨4620,130584742,2,1,1,1,1,0⟩,
  ⟨4680,99490668,3,2,1,0,0,1⟩,
  ⟨5005,24064048,0,0,1,1,1,1⟩,
  ⟨5040,-45078086,4,2,1,1,0,0⟩,
  ⟨5148,-62020684,2,2,0,0,1,1⟩,
  ⟨5460,69046967,2,1,1,1,0,1⟩,
  ⟨5544,-26142977,3,2,0,1,1,0⟩,
  ⟨5720,79535915,3,0,1,0,1,1⟩,
  ⟨6006,-109957504,1,1,0,1,1,1⟩,
  ⟨6160,-174509715,4,0,1,1,1,0⟩,
  ⟨6435,123291125,0,2,1,0,1,1⟩,
  ⟨6552,-237156242,3,2,0,1,0,1⟩,
  ⟨6864,5796257,4,1,0,0,1,1⟩,
  ⟨6930,59561763,1,2,1,1,1,0⟩,
  ⟨7280,145052543,4,0,1,1,0,1⟩,
  ⟨7920,10602291,4,2,1,0,1,0⟩,
  ⟨8008,141799210,3,0,0,1,1,1⟩,
  ⟨8190,175722993,1,2,1,1,0,1⟩,
  ⟨8580,-77810616,2,1,1,0,1,1⟩,
  ⟨9009,-124638489,0,2,0,1,1,1⟩,
  ⟨9240,-147863842,3,1,1,1,1,0⟩,
  ⟨9360,-15333371,4,2,1,0,0,1⟩,
  ⟨10010,-132908131,1,0,1,1,1,1⟩,
  ⟨10296,64756804,3,2,0,0,1,1⟩,
  ⟨10920,210272597,3,1,1,1,0,1⟩,
  ⟨11088,-27622255,4,2,0,1,1,0⟩,
  ⟨11440,47005452,4,0,1,0,1,1⟩,
  ⟨12012,126698676,2,1,0,1,1,1⟩,
  ⟨12870,-229162395,1,2,1,0,1,1⟩,
  ⟨13104,174650863,4,2,0,1,0,1⟩,
  ⟨13860,-78008238,2,2,1,1,1,0⟩,
  ⟨15015,-103295685,0,1,1,1,1,1⟩,
  ⟨16016,-107478639,4,0,0,1,1,1⟩,
  ⟨16380,-127481187,2,2,1,1,0,1⟩,
  ⟨17160,-65731143,3,1,1,0,1,1⟩,
  ⟨18018,134867584,1,2,0,1,1,1⟩,
  ⟨18480,289097516,4,1,1,1,1,0⟩,
  ⟨20020,190892997,2,0,1,1,1,1⟩,
  ⟨20592,-104473617,4,2,0,0,1,1⟩,
  ⟨21840,-163023865,4,1,1,1,0,1⟩,
  ⟨24024,-205673858,3,1,0,1,1,1⟩,
  ⟨25740,74452652,2,2,1,0,1,1⟩,
  ⟨27720,-35544926,3,2,1,1,1,0⟩,
  ⟨30030,232474665,1,1,1,1,1,1⟩,
  ⟨32760,-156998696,3,2,1,1,0,1⟩,
  ⟨34320,-4029686,4,1,1,0,1,1⟩,
  ⟨36036,-124488864,2,2,0,1,1,1⟩,
  ⟨40040,-202116439,3,0,1,1,1,1⟩,
  ⟨45045,196217528,0,2,1,1,1,1⟩,
  ⟨48048,211262659,4,1,0,1,1,1⟩,
  ⟨51480,-18760224,3,2,1,0,1,1⟩,
  ⟨55440,-60402275,4,2,1,1,1,0⟩,
  ⟨60060,-27910936,2,1,1,1,1,1⟩,
  ⟨65520,-39465597,4,2,1,1,0,1⟩,
  ⟨72072,183171581,3,2,0,1,1,1⟩,
  ⟨80080,49191621,4,0,1,1,1,1⟩,
  ⟨90090,-344006953,1,2,1,1,1,1⟩,
  ⟨102960,-98298553,4,2,1,0,1,1⟩,
  ⟨120120,5028539,3,1,1,1,1,1⟩,
  ⟨144144,-88267087,4,2,0,1,1,1⟩,
  ⟨180180,-37159533,2,2,1,1,1,1⟩,
  ⟨240240,-124663160,4,1,1,1,1,1⟩,
  ⟨360360,-43160204,3,2,1,1,1,1⟩,
  ⟨720720,-320116495,4,2,1,1,1,1⟩]

def WU : Weights := entriesU.map asWeight

def QU : ℕ := 16777216

def RU : Runs := [(1,96,16777216),(17,126,254167)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def entriesUOK : entriesU.all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def pairsUOK : ∀ p∈WU, 0<p.1 ∧ p.1∣P := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def meanUOK : fW WU P = 0 := by decide +kernel

theorem posU : ∀ p∈WU, 1≤p.1 := fun p hp => (pairsUOK p hp).1

theorem pos0U : ∀ p∈WU, 0<p.1 := posU

theorem divU : ∀ p∈WU, p.1∣P := fun p hp => (pairsUOK p hp).2

theorem runsUOK : ∀ r∈RU, 1≤r.1 ∧ r.1≤r.2.1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def absUExact : PackedFloor.totalAbs WU = 12496966287 := by decide +kernel

theorem absU : absW WU = 12496966287 := by rw [absW_eq,absUExact]; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def sizeU : PackedFloor.totalAbs WU*P<2^53 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private def smallU : ∀ k<126, 1≤k → hR RU k ≤ fW WU k := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU00 : PackedFloor.sliceOK 0 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU01 : PackedFloor.sliceOK 45045 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU02 : PackedFloor.sliceOK 90090 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU03 : PackedFloor.sliceOK 135135 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU04 : PackedFloor.sliceOK 180180 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU05 : PackedFloor.sliceOK 225225 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU06 : PackedFloor.sliceOK 270270 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU07 : PackedFloor.sliceOK 315315 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU08 : PackedFloor.sliceOK 360360 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU09 : PackedFloor.sliceOK 405405 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU10 : PackedFloor.sliceOK 450450 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU11 : PackedFloor.sliceOK 495495 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU12 : PackedFloor.sliceOK 540540 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU13 : PackedFloor.sliceOK 585585 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU14 : PackedFloor.sliceOK 630630 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU15 : PackedFloor.sliceOK 675675 45045 53 0 WU = true := by decide +kernel

theorem allU :
    ∀ k<P, 0 ≤ 0+PackedFloor.floorValue WU k := by
  intro k hk
  change k<720720 at hk
  by_cases hb0 : k<45045
  · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
      (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU00 (by omega) hb0
  · by_cases hb1 : k<90090
    · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
        (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU01 (by omega) hb1
    · by_cases hb2 : k<135135
      · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
          (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU02 (by omega) hb2
      · by_cases hb3 : k<180180
        · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
            (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU03 (by omega) hb3
        · by_cases hb4 : k<225225
          · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
              (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU04 (by omega) hb4
          · by_cases hb5 : k<270270
            · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU05 (by omega) hb5
            · by_cases hb6 : k<315315
              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                  (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU06 (by omega) hb6
              · by_cases hb7 : k<360360
                · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                    (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU07 (by omega) hb7
                · by_cases hb8 : k<405405
                  · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                      (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU08 (by omega) hb8
                  · by_cases hb9 : k<450450
                    · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                        (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU09 (by omega) hb9
                    · by_cases hb10 : k<495495
                      · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                          (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU10 (by omega) hb10
                      · by_cases hb11 : k<540540
                        · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                            (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU11 (by omega) hb11
                        · by_cases hb12 : k<585585
                          · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                              (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU12 (by omega) hb12
                          · by_cases hb13 : k<630630
                            · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU13 (by omega) hb13
                            · by_cases hb14 : k<675675
                              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                  (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU14 (by omega) hb14
                              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                    (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU15 (by omega) hk

theorem pointU : ∀ k, 1≤k → hR RU k ≤ fW WU k := by
  apply upper_pt WU RU P 126 (by decide) divU meanUOK (by decide) smallU
  intro k hk
  simpa only [zero_add,floor_eq] using allU k hk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU2 : logCoeff LogEntry.e2 entriesU = (298788301951/45045 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU3 : logCoeff LogEntry.e3 entriesU = (814596280657/240240 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU5 : logCoeff LogEntry.e5 entriesU = (252761404195/144144 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU7 : logCoeff LogEntry.e7 entriesU = (120475000003/102960 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU11 : logCoeff LogEntry.e11 entriesU = (64644032483/65520 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU13 : logCoeff LogEntry.e13 entriesU = (349355579/693 : ℚ) := by decide +kernel

theorem KWUbound : KW WU ≤ (6672222650368/390625) := by
  rw [WU, KW_expand entriesU entriesUOK, coeffU2, coeffU3, coeffU5, coeffU7, coeffU11, coeffU13]
  push_cast
  linarith [log2_small,log2_large, log3_small,log3_large, log5_small,log5_large, log7_small,log7_large, log11_small,log11_large, log13_small,log13_large]

end A396456Interval

namespace A396456Interval
open Real Finset A357741Chebyshev

theorem lowerS (n : ℕ) : (9694/10000 : ℝ)*n - 2200*Real.sqrt n ≤ S n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S]
  have hx : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hC := (CW_bounds WL P (by decide) divL posL meanLOK n hn).1
  have hS := lower_struct WL RL QL pos0L runsLOK pointL n
  have hK := mul_le_mul_of_nonneg_right KWLbound hx
  have hlog := log_le_sqrt' n hn
  have hsqrt := one_le_sqrt_nat n hn
  rw [absL] at hC
  norm_num [RL,SR,QL] at hS
  linarith only [hC,hS,hK,hlog,hsqrt,hx]

private theorem floor96 (n : ℕ) : ((n/96:ℕ):ℝ) ≤ (n:ℝ)/96 := floor_le n 96
private theorem floor126 (n : ℕ) : ((n/126:ℕ):ℝ) ≤ (n:ℝ)/126 := floor_le n 126
private theorem floor17 (n : ℕ) : (n:ℝ)/17-1 ≤ ((n/17:ℕ):ℝ) := (cast_div_gt n 17).le

private theorem sqrt96 (n : ℕ) : Real.sqrt ((n/96:ℕ):ℝ) ≤ (103/1000:ℝ)*Real.sqrt n :=
  by
  apply sqrt_le_mul _ _ _ (by norm_num)
  have h := floor_le n 96
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith
private theorem sqrt126 (n : ℕ) : Real.sqrt ((n/126:ℕ):ℝ) ≤ (90/1000:ℝ)*Real.sqrt n :=
  by
  apply sqrt_le_mul _ _ _ (by norm_num)
  have h := floor_le n 126
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith
private theorem sqrt17 (n : ℕ) : Real.sqrt ((n/17:ℕ):ℝ) ≤ (243/1000:ℝ)*Real.sqrt n :=
  by
  apply sqrt_le_mul _ _ _ (by norm_num)
  have h := floor_le n 17
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

theorem upperS (n : ℕ) : S n ≤ (10286/10000 : ℝ)*n+1600*Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S]
  have hx : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hC := (CW_bounds WU P (by decide) divU posU meanUOK n hn).2
  have hS := upper_struct WU RU pos0U runsUOK pointU n
  have hK := mul_le_mul_of_nonneg_right KWUbound hx
  have hlog := log_le_sqrt' n hn
  have hsqrt := one_le_sqrt_nat n hn
  have h96 := S_le_U1_7 (n/96)
  have h126 := S_le_U1_7 (n/126)
  have h17 := S_ge_L1_7 (n/17)
  rw [absU] at hC
  norm_num [RU,SR] at hS
  linarith only [hC,hS,hK,hlog,hsqrt,hx,h96,h126,h17,floor96 n,floor126 n,floor17 n,sqrt96 n,sqrt126 n,sqrt17 n]

private theorem sqrtLarge {n : ℕ} (h : 10^16 ≤ n) : (10^8:ℝ) ≤ Real.sqrt n := by
  have hR : (10^16:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  have a := Real.sqrt_le_sqrt hR
  rw [show (10^16:ℝ)=(10^8)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤10^8)] at a
  exact a

private theorem fourthLarge {n : ℕ} (h : 10^16 ≤ n) : (10^4:ℝ) ≤ Real.sqrt (Real.sqrt n) := by
  have a := Real.sqrt_le_sqrt (sqrtLarge h)
  rw [show (10^8:ℝ)=(10^4)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤10^4)] at a
  exact a

private theorem log_thinned {n : ℕ} (h : 10^16 ≤ n) :
    2*Real.log n*Real.sqrt n ≤ (8/10000:ℝ)*n := by
  let r := Real.sqrt (Real.sqrt n)
  have hR : (10^4:ℝ) ≤ r := fourthLarge h
  have hr0 : 0<r := by linarith
  have hr2 : r^2=Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r^4=(n:ℝ) := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hr2,Real.sq_sqrt (by positivity)]
  have hlog := Real.log_le_sub_one_of_pos hr0
  have hlogn : Real.log n = 4*Real.log r := by rw [← hr4,Real.log_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_right (show 2*Real.log n≤8*r by linarith) (Real.sqrt_nonneg (n:ℝ))
  have hcube := mul_le_mul_of_nonneg_right hR (show 0≤r^3 by positivity)
  calc
    _ ≤ 8*r*Real.sqrt n := hmul
    _ = 8*r^3 := by rw [← hr2]; ring
    _ ≤ (8/10000:ℝ)*n := by rw [← hr4]; nlinarith only [hcube]

theorem theta_lower (n : ℕ) (h : 10^16 ≤ n) : (9684/10000:ℝ)*n ≤ Chebyshev.theta (n:ℝ) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have h0 := lowerS n
  have hmul := mul_le_mul_of_nonneg_right (sqrtLarge h) (Real.sqrt_nonneg (n:ℝ))
  have hs := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  have lg := log_thinned h
  have err := Chebyshev.psi_sub_theta_le hn
  rw [psi_nat] at err
  nlinarith only [h0,err,hmul,hs,lg]

theorem theta_upper (n : ℕ) (h : 10^16 ≤ n) : Chebyshev.theta (n:ℝ) ≤ (10296/10000:ℝ)*n := by
  have h0 := upperS n
  have hmul := mul_le_mul_of_nonneg_right (sqrtLarge h) (Real.sqrt_nonneg (n:ℝ))
  have hs := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  have hu := Chebyshev.theta_le_psi (n:ℝ)
  rw [psi_nat] at hu
  nlinarith only [h0,hu,hmul,hs]

theorem largeGap (x : ℕ) (hx : 10^16 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x<p ∧ 15*p≤16*x := by
  let y := (16*x)/15
  have hxy : x≤y := (Nat.le_div_iff_mul_le (by decide : 0<15)).mpr (by omega)
  have hy : 10^16≤y := hx.trans hxy
  have lo : (16/15 : ℝ)*x-1 < (y:ℝ) := by
    have g := cast_div_gt (16*x) 15
    push_cast at g
    have em : (16:ℝ)*x/15 = (16/15:ℝ)*x := by ring
    simpa [y,em] using g
  have thx := theta_upper x hx
  have thy := theta_lower y hy
  have hXR : (10^16:ℝ)≤x := by exact_mod_cast hx
  have rise : Chebyshev.theta (x:ℝ) < Chebyshev.theta (y:ℝ) := by linarith only [lo,thx,thy,hXR]
  by_contra! none
  have nop : ∀ p, p.Prime → x<p → y<p := by
    intro p hp hxP
    by_contra! hpy
    have hnop := none p hp hxP
    have := (Nat.le_div_iff_mul_le (by decide : 0<15)).mp hpy
    omega
  exact (ne_of_lt rise) (theta_eq_of_no_prime x y hxy nop).symm

end A396456Interval

/-! The finite ladder uses the Pocklington and Lucas verifier from our checked A376118 proof. -/
namespace CryptPrime

/-- Radix-16 modular powering. The kernel computes each bounded power on literals. -/
def windowMod (n a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % n
  | t+1, e => if e = 0 then 1 % n else
    let r := windowMod n a t (e / 16)
    (r^16 * a^(e%16)) % n

theorem windowMod_cast (n a t e : Nat) (he : e < 16^t) :
    ((windowMod n a t e : Nat) : ZMod n) = (a : ZMod n)^e := by
  induction t generalizing e with
  | zero =>
    have hz : e = 0 := by simpa using he
    simp [windowMod, hz, ZMod.natCast_mod]
  | succ t ih =>
    by_cases hz : e = 0
    · simp [windowMod, hz, ZMod.natCast_mod]
    rw [windowMod, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have ht : e / 16 < 16^t := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).2 (by simpa [pow_succ] using he)
    rw [ih _ ht, ← pow_mul, ← pow_add]
    congr 1
    omega

def residue (n a e : Nat) := windowMod n a 20 e

theorem residue_spec {n a e : Nat} (he : e < 2^80) :
    residue n a e = ((a : ZMod n)^e).val := by
  have hw : e < 16^20 := he
  rw [← windowMod_cast n a 20 e hw, ZMod.val_natCast]
  unfold residue
  cases e with
  | zero => simp [windowMod]
  | succ e => simp [windowMod, Nat.mod_mod]

end CryptPrime

namespace CryptPrime

/-- Check the orders for all omitted prime factors, reusing the powers shared by successive checks. -/
def orderChain (n : Nat) : List Nat → Nat → Bool
  | [],b => b%n == 1
  | q::qs,b => residue n b qs.prod != 1 && orderChain n qs (residue n b q)

theorem residue_cast {n a e : Nat} (h : e<2^80) :
    ((residue n a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  exact windowMod_cast n a 20 e h

theorem orderChain_sound {n : Nat} (pos : 1<n) (qs : List Nat) (b : Nat)
    (factors : ∀ q ∈ qs, 0<q ∧ q<2^80) (size : qs.prod < 2^80) (ok : orderChain n qs b = true) :
    (b : ZMod n)^qs.prod = 1 ∧ ∀ q ∈ qs, (b : ZMod n)^(qs.prod / q) ≠ 1 := by
  let : NeZero n := ⟨by omega⟩
  induction qs generalizing b with
  | nil =>
    have h : b%n=1 := by simpa [orderChain] using ok
    constructor
    · simp only [List.prod_nil,pow_one]
      apply ZMod.val_injective
      rw [ZMod.val_natCast,h,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos]
    · simp
  | cons q qs ih =>
    have qok := factors q (by simp)
    have small : qs.prod<2^80 := by
      rw [List.prod_cons] at size
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ qok.1) size
    simp only [orderChain,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨full,except⟩ := ih (residue n b q) (fun r hr => factors r (by simp [hr])) small ok.2
    rw [residue_cast qok.2,← pow_mul] at full
    constructor
    · simpa [List.prod_cons] using full
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | htail
      · simp only [List.prod_cons,Nat.mul_div_cancel_left _ qok.1]
        intro bad
        have ev := congrArg ZMod.val bad
        rw [← residue_spec small,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos] at ev
        exact ok.1 ev
      · have no := except k htail
        rw [residue_cast qok.2,← pow_mul] at no
        simpa only [List.prod_cons,Nat.mul_div_assoc q (List.dvd_prod htail)] using no

def fusedTest (n a : Nat) (fs : List Nat) :=
  let ds := fs.eraseDups.reverse
  let exp := (n-1)/ds.prod
  decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
  decide (0<ds.prod ∧ ds.prod<2^80 ∧ exp<2^80) && exp*ds.prod == n-1 &&
  ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a exp)

theorem fusedPrime (n a : Nat) (fs : List Nat) (pr : ∀ q ∈ fs, Nat.Prime q)
    (ok : fusedTest n a fs = true) : n.Prime := by
  let ds := fs.eraseDups.reverse
  let e := (n-1)/ds.prod
  change (decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
    decide (0<ds.prod ∧ ds.prod<2^80 ∧ e<2^80) && e*ds.prod == n-1 &&
    ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a e)) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨pos,_⟩,prod⟩,⟨_,sb,eb⟩⟩,product⟩,dsb⟩,chain⟩ := ok
  obtain ⟨all,proper⟩ := orderChain_sound pos ds (residue n a e)
    (fun q h => of_decide_eq_true (List.all_eq_true.mp dsb q h)) sb chain
  rw [residue_cast eb,← pow_mul,product] at all
  apply lucas_primality n (a : ZMod n) all
  intro q hq dv
  have mem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun v hv => Nat.prime_iff.mp (pr v hv)) (prod.symm ▸ dv)
  have md : q ∈ ds := by simpa [ds] using mem
  have bad := proper q md
  rw [residue_cast eb,← pow_mul] at bad
  rw [← product,Nat.mul_div_assoc e (List.dvd_prod md)]
  exact bad

end CryptPrime

namespace CryptPrime.Stream

/-- Return multiplicity and remaining cofactor. A fixed fuel also handles malformed input. -/
def strip (p : Nat) : Nat → Nat → Nat × Nat
  | 0,n => (0,n)
  | fuel+1,n => if n > 0 && p > 1 && n%p == 0 then
      let (e,r) := strip p fuel (n/p)
      (e+1,r)
    else (0,n)

def peelSmallAux : List Nat → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | p::ps,n,acc => if n=1 then (acc.reverse,1) else
    let (e,q) := strip p 80 n
    peelSmallAux ps q (List.replicate e p ++ acc)



def peelBig : Nat → Nat → Nat → List Nat × Nat
  | 0,n,b => (if n=1 then [] else [n],b)
  | fuel+1,n,b =>
    if n ≤ 1 then ([],b) else
    if b%2=0 then ([n],b/2) else
      let radix := 2^((n.log2+2)/2)
      let p := (b/2) % radix
      let (e,r) := strip p 80 n
      let (fs,bits) := peelBig fuel r (b/(2*radix))
      (List.replicate e p ++ fs,bits)

def noDivisors (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | count+1,d => n%d != 0 && noDivisors n count (d+1)

theorem noDivisors_sound {n d k count : Nat} (ok : noDivisors n count d = true)
    (lo : d ≤ k) (hi : k < d+count) : ¬ k ∣ n := by
  induction count generalizing d with
  | zero => omega
  | succ count ih =>
    simp only [noDivisors,Bool.and_eq_true,bne_iff_ne] at ok
    by_cases eq : k=d
    · subst k
      exact fun h => ok.1 (Nat.mod_eq_zero_of_dvd h)
    · exact ih ok.2 (by omega) (by omega)

def smallPrime (n : Nat) := decide (2 ≤ n) && noDivisors n (n.sqrt-1) 2

theorem smallPrime_sound {n : Nat} (ok : smallPrime n = true) : n.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨ok.1,fun k lower upper => noDivisors_sound ok.2 lower (by omega)⟩


abbrev Trial := List (Nat × List Nat)

def groupedPeel : Trial → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | (product,ps)::more,n,acc =>
    if n=1 then (acc.reverse,1) else
    if n.gcd product = 1 then groupedPeel more n acc else
    let pair := peelSmallAux ps n []
    groupedPeel more pair.2 (pair.1.reverse ++ acc)

def firstPrimesProduct : Nat := 0x168e8fa52c7b0274ddc9a7b6bb14fb2437b91638cb25161bd004ef43565b5231faf88e13ab885ae0e7c20fc96ba3be15436f03d1602

set_option maxRecDepth 10000 in
private theorem firstDivisors : ∀ i : Fin 317, Nat.Prime i.val → i.val ∣ firstPrimesProduct := by
  decide +kernel

def quickSmall (n : Nat) := if n≤316 then smallPrime n else decide (2≤n ∧ n≤100000 ∧ n.gcd firstPrimesProduct=1)

theorem quickSmall_sound {n : Nat} (ok : quickSmall n = true) : n.Prime := by
  unfold quickSmall at ok
  split at ok
  next => exact smallPrime_sound ok
  next =>
    obtain ⟨low,high,unit⟩ := of_decide_eq_true ok
    by_contra bad
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have sqbound := Nat.minFac_sq_le_self (by omega : 0<n) bad
    have small : n.minFac < 317 := by
      by_contra! big
      have both := Nat.mul_le_mul big big
      rw [sq] at sqbound
      omega
    have divides := firstDivisors ⟨n.minFac,small⟩ hp
    have d := Nat.dvd_gcd (Nat.minFac_dvd n) divides
    rw [unit] at d
    have e := Nat.dvd_one.mp d
    have h := hp.one_lt
    omega
/-! Fast Pocklington certificates when a single prime factor suffices. -/
theorem residue_nat (n a e : Nat) (he : e < 2^80) : residue n a e = a^e % n := by
  rw [residue_spec he, ← Nat.cast_pow, ZMod.val_natCast]

def pockTest (n q b : Nat) := decide (1 < n ∧ n < q*q ∧ q < 2^80 ∧ 1 ≤ b) &&
  residue n b q == 1 && (b-1).gcd n == 1

theorem pock_sound {n q b : Nat} (hq : q.Prime) (ok : pockTest n q b = true) : n.Prime := by
  simp only [pockTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,big,qlim,hb⟩,one⟩,cop⟩ := ok
  have hn0 : 0 < n := by omega
  by_contra bad
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hm : b^q ≡ 1 [MOD n] := by
    change b^q % n = 1 % n
    rw [← residue_nat n b q qlim, one, Nat.mod_eq_of_lt hn]
  have hz : (b : ZMod p)^q = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hpn)
  have hnz : (b : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hq.ne_zero] at hz
    exact zero_ne_one hz
  have hn1 : (b : ZMod p) ≠ 1 := by
    intro e
    have hmod : b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_one] using e)
    have hd : p ∣ b-1 := (Nat.modEq_iff_dvd' hb).mp hmod.symm
    have both := Nat.dvd_gcd hd hpn
    rw [cop] at both
    exact hp.not_dvd_one both
  have horder : orderOf (b : ZMod p) = q := by
    obtain h | h := (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hz)
    · exact (hn1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have qdvd : q ∣ p-1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have qle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) qdvd
  have pq : q ≤ p := by omega
  have sq : p*p ≤ n := by simpa [p,pow_two] using (Nat.minFac_sq_le_self hn0 bad)
  exact (not_le_of_gt big) ((Nat.mul_le_mul pq pq).trans sq)


end CryptPrime.Stream

namespace CryptPrime.Stream

def compactTrial : Trial := [(32589158477190044730, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]), (16137160443118396219519316344231, [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]), (697874479951793629033168838113351811, [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]), (531686064517938582361758945535187680969, [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]), (313, [313])]

def smoothProduct : Nat := 0x484fb71e1b2f11cd9888b5b7b80fcc447cd20a80eba678d193852bb4bfd8256815c3c794ab8a374595d65d48e4eef00931d26a0af18121b82a1252ef01d367bf012535fa7df2fd35051aa77ac80ce9e957c9e3f88a08eca526f5c070701df89099da3c6cb9ba9105e70b131f9f38fe84a183398246913c02e8a53c03cca3b9bedea63c740035b5e9c32d1df4e098a0e0f220c2b4e01d89432ec82889f8956766db88a9a8640b9332c09429747d153e8eb376287db2dce857b73090a359f656f4df6d19f9ec4862d5386ddb165703cf8f627b4ea77ef45fb47e38c3dad1b90e05fcf8ec98b238c6b7dc9e11be021ef32aed416fd253462544592f17840fbb2612fa1fae592d39ec53702407c72afa08636f453563904e407b7e11c094bc73deeffcbd0cc3026c7e4c99b902435fa1467b50da84217c604c80603a681752425b92ab02790e0dd31b15bd28e4e12b7807b96c4b6a5fc3a0c494c8cd8976c16d21ef519d6cbcf92fb78a890524c0a6f565ad2acf8de0ba5492f02ab7623f9a1b5af0a3341534c0d13b02394e31fe7c1ba2c77948157117b51fb1d2a8e7e654999817c62fd9ba7a6f9aa016fc41cf1bc560b389999a73285a002db83df3239d4c7dafa4a6403ce0885f244a737d6ba43afd7444063df07ff7a7b37658591dc08ee5432691fe625991143455759c87e0bdbb1a7038fea6b67a8b20cb6af2ca8446dcce703d9b9adc815a0438da4fb3389648644fedd452e4da565b550000000000000000

/-- Decode a positive Elias gamma code by locating the trailing zero run. -/
def gammaFast (b : Nat) : Nat × Nat :=
  if b = 0 then (1,0) else
    let z := (b ^^^ (b-1)).log2
    let low := (b >>> (z+1)) &&& ((1 <<< z)-1)
    ((1 <<< z)+low, b >>> (2*z+1))

def fastCollect (check : Nat → Nat → Option Nat) : List Nat → Nat → Option Nat
  | [],b => some b
  | q::qs,b => do
    let r ← check q b
    fastCollect check qs r

def verifyFast : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,n,bits =>
    if n ≤ 100000 then if quickSmall n then some bits else none
    else
      let dec := gammaFast (bits >>> 1)
      if bits % 2 = 1 then do
        let resize := gammaFast dec.2
        let m := resize.1 * (n-1).gcd smoothProduct
        let q := (n-1)/m
        let t ← verifyFast fuel q resize.2
        if pockTest n q (residue n (dec.1+1) m) then some t else none
      else do
        let small := groupedPeel compactTrial (n-1) []
        let large := peelBig 32 small.2 dec.2
        let fs := small.1++large.1
        let t ← fastCollect (verifyFast fuel) fs.eraseDups large.2
        if fusedTest n (dec.1+1) fs then some t else none

theorem fastCollect_sound {check : Nat → Nat → Option Nat}
    (sound : ∀ q b r, check q b = some r → q.Prime)
    {fs : List Nat} {b r : Nat} (ok : fastCollect check fs b = some r) :
    ∀ q ∈ fs, q.Prime := by
  induction fs generalizing b with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    cases hx : check p b with
    | none => simp [fastCollect,hx] at ok
    | some next =>
      have later : fastCollect check ps next = some r := by simpa [fastCollect,hx] using ok
      rcases List.mem_cons.mp hq with eq | tl
      · subst q
        exact sound _ _ _ hx
      · exact ih later q tl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem verifyFast_sound {fuel n b r : Nat} (ok : verifyFast fuel n b = some r) : n.Prime := by
  induction fuel generalizing n b r with
  | zero => simp [verifyFast] at ok
  | succ fuel ih =>
    by_cases small : n ≤ 100000
    · by_cases s : quickSmall n = true
      · exact quickSmall_sound s
      · simp [verifyFast,small,s] at ok
    · let a := (gammaFast (b >>> 1)).1
      let args := (gammaFast (b >>> 1)).2
      by_cases mode : b%2=1
      · let m := (gammaFast args).1 * (n-1).gcd smoothProduct
        let q := (n-1)/m
        let t := (gammaFast args).2
        change (if n ≤ 100000 then _ else if b%2=1 then _ else _) = _ at ok
        rw [if_neg small, if_pos mode] at ok
        change (do
          let rest ← verifyFast fuel q t
          if pockTest n q (residue n (a+1) m) then some rest else none) = some r at ok
        cases hq : verifyFast fuel q t with
        | none => simp [hq] at ok
        | some rest =>
          by_cases valid : pockTest n q (residue n (a+1) m) = true
          · exact pock_sound (ih hq) valid
          · simp [hq,valid] at ok
      · let sm := groupedPeel compactTrial (n-1) []
        let lg := peelBig 32 sm.2 args
        let fs := sm.1++lg.1
        change (if n ≤ 100000 then _ else if b%2=1 then _ else _) = _ at ok
        rw [if_neg small, if_neg mode] at ok
        change (do
          let rest ← fastCollect (verifyFast fuel) fs.eraseDups lg.2
          if fusedTest n (a+1) fs then some rest else none) = some r at ok
        cases hf : fastCollect (verifyFast fuel) fs.eraseDups lg.2 with
        | none => simp [hf] at ok
        | some rest =>
          by_cases valid : fusedTest n (a+1) fs = true
          · have pr := fastCollect_sound (fun _ _ _ h => ih h) hf
            exact fusedPrime n (a+1) fs (fun q hq => pr q (by simpa using hq)) valid
          · simp [hf,valid] at ok

end CryptPrime.Stream


namespace A396456Interval
open CryptPrime.Stream

def certified (z : ℕ×ℕ) : Bool := verifyFast 64 z.1 z.2 == some 0

theorem certified_prime {z : ℕ×ℕ} (h : certified z = true) : z.1.Prime := by
  simp only [certified,beq_iff_eq] at h
  exact verifyFast_sound h

def ladderOK : ℕ → List ℕ → Bool
  | a,[] => decide (10^16 ≤ a)
  | a,p::ps => decide (a<p ∧ 15*p ≤ 16*a) && ladderOK p ps

theorem ladder_interval {a x : ℕ} {ps : List ℕ} (h : ladderOK a ps = true)
    (pr : ∀ p∈ps, p.Prime) (ha : a≤x) (hx : x<10^16) :
    ∃ p : ℕ, p.Prime ∧ x<p ∧ 15*p≤16*x := by
  induction ps generalizing a with
  | nil =>
    have ex : 10^16 ≤ a := of_decide_eq_true h
    omega
  | cons p ps ih =>
    simp only [ladderOK,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hxp : x<p
    · exact ⟨p,pr p (by simp),hxp,by omega⟩
    · exact ih h.2 (fun z hz => pr z (by simp [hz])) (by omega)

end A396456Interval

namespace A396456Interval
open CryptPrime.Stream
private def ladderPack0 : List (ℕ×ℕ) := [(423179,0x2),(451387,0x2),(481469,0x2),(513533,0x2),(547763,0x27),(584279,0x30b50),(623221,0x2),(664757,0x3f),(709057,0x7),(756323,0x2),(806737,0x50),(860513,0x7),(917869,0x18),(979037,0x147),(1044299,0x7),(1113899,0x9803),(1188151,0x4),(1267349,0x7),(1351837,0x7),(1441949,0x7)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass0 : ladderPack0.all certified = true := by decide +kernel

private def ladderPack1 : List (ℕ×ℕ) := [(1538077,0x3f),(1640609,0x4),(1749967,0x3f),(1866593,0x4),(1991027,0x27),(2123761,0x7),(2265331,0x7),(2416331,0x7),(2577413,0x3f),(2749237,0x2),(2932511,0x7),(3128011,0x30),(3336523,0x7),(3558953,0x343f),(3796211,0x7),(4049291,0x7),(4319243,0x1ff),(4607191,0x4),(4914307,0x7),(5241893,0x3f)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass1 : ladderPack1.all certified = true := by decide +kernel

private def ladderPack2 : List (ℕ×ℕ) := [(5591309,0x7),(5964041,0xc7),(6361627,0x147),(6785731,0x7),(7238113,0x7),(7720649,0x18),(8235329,0x3f),(8784343,0x4),(9369961,0xb0),(9994613,0x17),(10660907,0x7),(11371621,0x50),(12129707,0x7),(12938347,0x2),(13800883,0x7),(14720941,0x18),(15702317,0x3f),(16749121,0xa0),(17865721,0x7),(19056757,0x3f)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass2 : ladderPack2.all certified = true := by decide +kernel

private def ladderPack3 : List (ℕ×ℕ) := [(20327191,0x7),(21682337,0x7),(23127821,0x7),(24669661,0x7),(26314303,0x7),(28068587,0x7),(29939807,0x7),(31935793,0x30),(34064837,0x2),(36335821,0x3f),(38758199,0xe9e8),(41342071,0xb0),(44098157,0x7),(47038027,0x7),(50173883,0x3f),(53518807,0x18),(57086699,0x2),(60892451,0x18),(64951907,0x3f),(69282029,0x17)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass3 : ladderPack3.all certified = true := by decide +kernel

private def ladderPack4 : List (ℕ×ℕ) := [(73900811,0x107),(78827479,0x3f),(84082631,0x3f),(89688133,0x8),(95667331,0x7),(102045137,0x23f),(108848141,0x2),(116104673,0x27),(123844979,0xc2ae),(132101309,0x67c03),(140908057,0x12cc8),(150301903,0x3f),(160322003,0x17ae),(171010121,0x1ff),(182410793,0x7),(194571497,0x4),(207542917,0x7),(221379107,0x2),(236137703,0x38c7003),(251880193,0x28)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass4 : ladderPack4.all certified = true := by decide +kernel

private def ladderPack5 : List (ℕ×ℕ) := [(268672123,0x3f),(286583567,0x1a105803),(305689129,0x39390),(326068403,0x2),(347806241,0x50),(370993321,0x47),(395726203,0x3f),(422107921,0x1a0),(450248443,0x2),(480264997,0xe0d3f),(512282653,0x3f),(546434821,0x3f),(582863807,0x1ff),(621721393,0x227c8),(663169433,0x1ff),(707380711,0x3f),(754539421,0x2),(804842029,0x132e),(858498143,0x2efa87),(915731339,0x690e)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass5 : ladderPack5.all certified = true := by decide +kernel

private def ladderPack6 : List (ℕ×ℕ) := [(976780093,0x2),(1041898757,0x1ff),(1111358657,0x63f),(1185449201,0x4),(1264479143,0xc6c8),(1348777751,0x3f6c20),(1438696241,0x31b4),(1534609313,0x17),(1636916563,0xbf),(1746044323,0x2e7e8),(1862447267,0x3f),(1986610411,0x3f),(2119051069,0xd1ad8),(2260321123,0x2),(2411009171,0x287),(2571743107,0x175c03),(2743192619,0x29ef0003),(2926072103,0x22ac8),(3121143563,0x2),(3329219779,0x107)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass6 : ladderPack6.all certified = true := by decide +kernel

private def ladderPack7 : List (ℕ×ℕ) := [(3551167751,0x1ff),(3787912231,0xe93803),(4040439707,0x38363f),(4309802351,0x3f),(4597122451,0xfff),(4903597271,0x3f),(5230503709,0x3fe23803),(5579203937,0x270f4),(5951150833,0xbf),(6347894209,0x17),(6771087121,0x3f),(7222492897,0x42fc8),(7703992411,0x30bf7),(8217591857,0x1ff),(8765431289,0x18),(9349793351,0x17),(9973112893,0x3f),(10637987057,0x287),(11347186181,0x9ee),(12103665257,0xc7)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass7 : ladderPack7.all certified = true := by decide +kernel

private def ladderPack8 : List (ℕ×ℕ) := [(12910576267,0xca74),(13771281331,0x212e),(14689366711,0x1ff),(15668657821,0x83f),(16713235009,0x83f),(17827450661,0x28f2b803),(19015947343,0x288c8),(20283677159,0x7f6b001f),(21635922299,0xe979ae),(23078317117,0x10177e),(24616871579,0x3f),(26257996319,0x1ff),(28008529313,0x203f4),(29875764599,0x8143e8),(31867482223,0xd074),(33991981013,0x229647),(36258113071,0xecf803),(38675320609,0xecf803),(41253675251,0x101d6e),(44003920267,0x17)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass8 : ladderPack8.all certified = true := by decide +kernel

private def ladderPack9 : List (ℕ×ℕ) := [(46937514941,0x3e45e),(50066682557,0x1cbe),(53404461373,0xb75e),(56964758791,0x23a602b74),(60762409369,0x287),(64813236641,0x106d5d8),(69134119039,0x1cbab74),(73743060289,0x1ff),(78659264239,0x14046dd8),(83903215169,0x3f),(89496762827,0x1a53f7),(95463213653,0x1460c03),(101827427887,0x5c1ff),(108615923069,0x28384c003),(115856984549,0xdaba87),(123580783507,0x161ff),(131819502377,0xfff),(140607469003,0x3f),(149981300243,0x2),(159980053577,0xc7)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass9 : ladderPack9.all certified = true := by decide +kernel

private def ladderPack10 : List (ℕ×ℕ) := [(170645390477,0x3f),(182021749837,0x2),(194156533147,0x13be),(207100301977,0x90780b3c8),(220906988773,0xbf),(235634121337,0x4632cc8),(251343062759,0x234c20),(268099266917,0x1202646e),(285972551353,0x8),(305037388109,0xfff),(325373213969,0x3f),(347064761557,0x1ff),(370202412299,0x19ff7),(394882573117,0x487),(421208077973,0x387647),(449288616467,0x181801bf7003),(479241190859,0x599c001e7c03),(511190603557,0x242e818001f),(545269977113,0xe4),(581621308883,0x2346e)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass10 : ladderPack10.all certified = true := by decide +kernel

private def ladderPack11 : List (ℕ×ℕ) := [(620396062787,0x5ff),(661755800287,0x3edc8),(705872853619,0xbb37c003),(752931043849,0x139f801f),(803126446757,0xbf),(856668209849,0x17),(913779423827,0x704a380143e),(974698052017,0x50730),(1039677922139,0xe5df6e),(1108989783571,0x13da7),(1182922435787,0x2354c003),(1261783931483,0x1ff),(1345902860227,0xe9c86e),(1435629717527,0x50fff),(1531338365317,0x1701c00c8c8),(1633427589659,0x1ff),(1742322762293,0x3e9e053ae),(1858477613087,0x7ecc8),(1982376120587,0x9e4601f),(2114534528621,0x1ff)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass11 : ladderPack11.all certified = true := by decide +kernel

private def ladderPack12 : List (ℕ×ℕ) := [(2255503497157,0x1402e5c8),(2405870396953,0xe13fb30),(2566261756741,0x267c03),(2737345873853,0x1fd9dc003),(2919835598773,0x4c7c95803),(3114491305319,0x86e07001f2e8),(3322124058997,0xe07ece),(3543598996253,0x183f),(3779838929297,0x3823cf4),(4031828191199,0x1d51801f),(4300616737243,0x3c1b003),(4587324519721,0x81d803),(4893146154367,0x1fd6eb0003),(5219355897991,0x398),(5567312957851,0xcf34),(5938467155029,0x27),(6334364965343,0xfe43f600003),(6756655963027,0xe5114c8),(7207099693879,0x1ff),(7687573006727,0x408)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass12 : ladderPack12.all certified = true := by decide +kernel

private def ladderPack13 : List (ℕ×ℕ) := [(8200077873773,0xb8d0c003),(8746749732013,0x7ea1f60003),(9329866380787,0x3a),(9951857472749,0x707de00d8e),(10615314637573,0x232fa7),(11323002280061,0x3f),(12077869098619,0x1f82e674),(12883060371847,0xbf),(13741931063279,0x1dabe001f),(14658059800829,0xa17ef8001f),(15635263787531,0x438c0ace47),(16677614706667,0x3b261c0003),(17789455687109,0x1ff),(18975419399539,0x1e92f7),(20240447359481,0x1ff),(21589810516739,0x7e7f9d80003),(23029131217837,0x302f6003),(24564406632349,0x38605e),(26202033741083,0x2c577),(27948835990459,0x1c59b747)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass13 : ladderPack13.all certified = true := by decide +kernel

private def ladderPack14 : List (ℕ×ℕ) := [(29812091723153,0x1ff),(31799564504599,0xbbb8f0003),(33919535471537,0x147),(36180837836263,0x17),(38592893692013,0xc3d7dc003),(41165753271431,0x5f0b8003),(43910136822809,0x18f37803),(46837479277487,0x807d3f),(49959977895973,0x44fa7),(53290643089037,0x887803),(56843352628297,0x3f),(60632909470181,0xf3d803),(64675103434817,0x1c30ab4),(68986776997097,0x44),(73585895463569,0x8b3e003),(78491621827789,0x5ff),(83724396616247,0x13fb7b001f),(89306023057301,0xe5342f7),(95259757927787,0x5ff),(101610408456287,0x7ebe9ff)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass14 : ladderPack14.all certified = true := by decide +kernel

private def ladderPack15 : List (ℕ×ℕ) := [(108384435686663,0x7fff),(115610064732433,0xfc10bf30),(123317402381237,0x745dc001f),(131538562539941,0x1f8475c0003),(140307800042567,0x1c172dc8),(149661653378737,0x1f9fb30003),(159639096937319,0xffb84c003),(170281703399749,0x407c01b8e),(181633816959719,0x602958600080f50),(193742738090333,0x3c821b28e43f),(206658920629687,0x20160750),(220436182004959,0xe066e74),(235131927471949,0x31f1960003),(250807389303379,0x3c680dc00003),(267527881923563,0x3cd84700003),(285363074051719,0x10928b001b8d8),(304387278988487,0x283b2b003),(324679764254353,0xb8e47),(346325081871217,0xfc71d3330),(369413420662631,0x75ec01f)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass15 : ladderPack15.all certified = true := by decide +kernel

private def ladderPack16 : List (ℕ×ℕ) := [(394040982040067,0xfff),(420310380842719,0x409f003),(448331072898889,0x23f3c03),(478219811092147,0x1ed602bbc000f9e),(510101131831601,0x1812e574),(544107873953617,0x3ef63f),(580381732217153,0x3883ee47),(619073847698291,0x3d8069d5e0003),(660345437544827,0x1d6b1da7),(704368466714477,0x1fb5ec003),(751326364495429,0x152f583f),(801414788795111,0x7f7c7f80003),(854842441381283,0x15b0018ce25c00003),(911831937473357,0x7fff),(972620733304897,0x388),(1037462115525193,0x3f),(1106626256560189,0x3f0d2bfc20),(1180401340330867,0x1f98f003),(1259094763019581,0x1ff),(1343034413887553,0x1ff)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass16 : ladderPack16.all certified = true := by decide +kernel

private def ladderPack17 : List (ℕ×ℕ) := [(1432570041479989,0xc049e60073ee),(1528074710911843,0x55801def003),(1629946358305963,0x7ea06003),(1738609448859683,0xa10f3f80205be),(1854516745450297,0x17fff),(1978151195146939,0x399b800ff),(2110027941490057,0x10093b50),(2250696470922677,0xc810314934),(2400742902317489,0x1c0471600078f4),(2560792429138613,0x70518c007430000f9e),(2731511924414503,0x387920c001a074),(2913612719375467,0x1aef029698004afe),(3107853567333821,0x20e74),(3315043805155981,0x3a08a5f7e),(3536046725499679,0x3b7c03),(3771783173866297,0x19de824d70001f),(4023235385457319,0x4b803e7f060003),(4291451077821133,0x1f7a7),(4577547816342539,0x3c81fd77),(4882717670765369,0x283c57003)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass17 : ladderPack17.all certified = true := by decide +kernel

private def ladderPack18 : List (ℕ×ℕ) := [(5208232182149707,0x2bc019995b7000003),(5555447660959661,0xbf),(5925810838356797,0x295cfd4f80003),(6320864894247223,0x9474),(6742255887197023,0x380a2b4),(7191739613010133,0x801aa780011de),(7671188920544101,0xbf),(8182601515247041,0xbf),(8728108282930163,0x47007ff),(9309982168458821,0x10269ba7),(9930647646356071,0xfff),(10592690822779697,0x7de859803)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
private def ladderPass18 : ladderPack18.all certified = true := by decide +kernel

def ladderPacks : List (List (ℕ×ℕ)) := [ladderPack0,ladderPack1,ladderPack2,ladderPack3,ladderPack4,ladderPack5,ladderPack6,ladderPack7,ladderPack8,ladderPack9,ladderPack10,ladderPack11,ladderPack12,ladderPack13,ladderPack14,ladderPack15,ladderPack16,ladderPack17,ladderPack18]
def primesTrail : List ℕ := ladderPacks.flatten.map Prod.fst

private theorem hcert : ladderPacks.flatten.all certified = true := by
  simp only [ladderPacks,List.all_flatten,List.all_cons,List.all_nil,Bool.true_and,
    ladderPass0, ladderPass1, ladderPass2, ladderPass3, ladderPass4, ladderPass5, ladderPass6, ladderPass7, ladderPass8, ladderPass9, ladderPass10, ladderPass11, ladderPass12, ladderPass13, ladderPass14, ladderPass15, ladderPass16, ladderPass17, ladderPass18]

private theorem hprime : ∀ p∈primesTrail, p.Prime := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  exact certified_prime ((List.all_eq_true.mp hcert) z hz)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 60000000 in
private def hchain : ladderOK 396738 primesTrail = true := by decide +kernel

end A396456Interval

open A396456Interval

theorem OMA.solution : OMA.R_oeis_a396456_R1.H2 := by
  intro x hx
  by_cases large : 10^16 ≤ x
  · exact largeGap x large
  · exact ladder_interval hchain hprime hx (Nat.lt_of_not_ge large)
