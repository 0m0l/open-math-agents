import OMAReductions.R_Erdos247_erdos_247_R1

open Filter Finset Real
open OMA.R_Erdos247_erdos_247_R1

namespace OMA.R_Erdos247_erdos_247_R1_H3_R1

/-- Clearing a rational denominator gives a uniform one-sided separation. -/
def H1 : Prop :=
  ∀ x : ℝ, ¬ Irrational x → ∃ c : ℝ, 0 < c ∧ ∀ m p : ℕ,
    (p : ℝ) / 2 ^ m < x → c ≤ 2 ^ m * (x - (p : ℝ) / 2 ^ m)

/-- Finite binary digit budget. By subadditivity of fractional part, each
summand contributes at most the geometric sum 1 over all shifts. -/
def H2 : Prop :=
  ∀ (n : ℕ → ℕ) (K N : ℕ),
    ∑ j ∈ range N, Int.fract ((2 : ℝ) ^ j *
      ∑ k ∈ range K, (1 : ℝ) / 2 ^ n k) ≤ (K : ℝ)

/-- Open Fourier estimate. Only a strict deficit from maximal real part
at frequency one is required, much weaker than equidistribution. -/
def H3 : Prop :=
  ∀ x : ℝ, Irrational x → IsAlgebraic ℚ x →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * N ≤ ∑ j ∈ range N, (1 - cos (2 * π * Int.fract (2 ^ j * x)))

lemma no_linear {n : ℕ → ℕ}
    (hl : atTop.limsup (fun k => (n k / k.succ : EReal)) = ⊤)
    (B : ℝ) (hb : ∀ᶠ k : ℕ in atTop, (n k : ℝ) ≤ B * (k.succ : ℝ)) : False := by
  apply (EReal.coe_lt_top B).not_ge
  rw [← hl]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hb] with k hk
  rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_coe_eq_natCast, ← EReal.coe_div,
    EReal.coe_le_coe_iff]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < k.succ)).mpr hk

lemma irr (h : H1) {n : ℕ → ℕ} (hn : StrictMono n)
    (hl : atTop.limsup (fun k => (n k / k.succ : EReal)) = ⊤) :
    Irrational (∑' k, (1 : ℝ) / 2 ^ n k) := by
  by_contra hr
  obtain ⟨c, hc, hs⟩ := h _ hr
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (2 / c) (by norm_num : (1 : ℝ) < 2)
  have gap (k : ℕ) : n (k+1) ≤ n k + d := by
    have ht := split_eq hn k
    rw [partial_eq hn k] at ht
    have hh := hs (n k) (∑ i ∈ range (k+1), 2 ^ (n k - n i))
      (by rw [ht]; exact lt_add_of_pos_right _ (tail_pos hn k))
    rw [ht, add_sub_cancel_left] at hh
    by_contra! he
    have hu := hh.trans (mul_le_mul_of_nonneg_left (tail_le hn k) (by positivity))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hu
    have hp : (2 : ℝ) ^ n k * 2 ^ d ≤ 2 ^ n (k+1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) he.le
    have hlower := mul_lt_mul_of_pos_left ((div_lt_iff₀ hc).mp hd)
      (by positivity : (0 : ℝ) < 2 ^ n k)
    nlinarith [mul_le_mul_of_nonneg_left hp hc.le]
  apply no_linear hl ((n 0 : ℝ) + d)
  apply Eventually.of_forall
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hg : (n (k+1) : ℝ) ≤ n k + (d : ℝ) := by exact_mod_cast gap k
    push_cast at *
    linarith [Nat.cast_nonneg (α := ℝ) (n 0)]

lemma budget (h : H2) {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    ∑ j ∈ range (n K), Int.fract ((2 : ℝ) ^ j * ∑' k, (1 : ℝ) / 2 ^ n k)
      ≤ (K.succ : ℝ) + 2 := by
  rw [split_eq hn K]
  set t := ∑' i, (1 : ℝ) / 2 ^ n (i + (K + 1))
  have ht : 0 ≤ t := (tail_pos hn K).le
  have hu : (2 : ℝ) ^ n K * t ≤ 2 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact (tail_le hn K).trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ (by norm_num) (hn.monotone (by omega))))
  simp_rw [mul_add]
  refine (sum_le_sum (fun j _ => Int.fract_add_le _ _)).trans ?_
  rw [sum_add_distrib]
  refine add_le_add (h n (K+1) (n K)) ?_
  calc
    _ ≤ ∑ j ∈ range (n K), (2 : ℝ) ^ j * t := by
      apply sum_le_sum
      intro j _
      exact sub_le_self _ (Int.cast_nonneg (Int.floor_nonneg.mpr (by positivity)))
    _ ≤ 2 := by
      rw [← sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      norm_num
      linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos247_erdos_247_R1.H3 := by
  intro h1 h2 h3 n hn hl _ _ ha
  obtain ⟨c, hc, hev⟩ := h3 _ (irr h1 hn hl) ha
  apply no_linear hl (6 * π / c)
  filter_upwards [hn.tendsto_atTop.eventually hev] with K hk
  have hu := budget h2 hn K
  have point (y : ℝ) : 1 - cos (2 * π * Int.fract y) ≤ 2 * π * Int.fract y := by
    have hp := abs_cos_sub_cos_le 0 (2 * π * Int.fract y)
    rw [cos_zero, zero_sub, abs_neg, abs_of_nonneg
      (show 0 ≤ 2 * π * Int.fract y by positivity)] at hp
    exact (le_abs_self _).trans hp
  have hs := hk.trans (sum_le_sum (fun j _ => point _))
  rw [← mul_sum] at hs
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have hb := hs.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  push_cast at *
  nlinarith [mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) K)]

end OMA.R_Erdos247_erdos_247_R1_H3_R1
