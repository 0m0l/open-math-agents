import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1
import Mathlib

open Filter Topology Finset

-- Credit: @leendertvang-dot
namespace OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R2

-- Descend separately for each sign. All errors telescope except for
-- a bounded initial segment, even though the two descents need not meet.
set_option maxHeartbeats 800000 in
lemma block_limit (S : ℕ → ℝ) (c : ℝ)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ s : ℝ, |s| = 1 → ∃ m : ℕ, n ≤ 3*m ∧ 3*m ≤ 2*n ∧
      s * (S n - S m - c * ((n : ℝ)^2 - (m : ℝ)^2)) ≤
        ε * ((n : ℝ)^2 - (m : ℝ)^2)) :
    Tendsto (fun n : ℕ => S n / (n : ℝ)^2) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb (ε/2) (half_pos he))
  let E : ℕ → ℝ := fun i => S i - c * (i : ℝ)^2
  let C := ∑ i ∈ range (N+1), |E i|
  have bound (s : ℝ) (hs : |s| = 1) (n : ℕ) :
      s * E n ≤ ε/2 * (n : ℝ)^2 + C := by
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n ≤ N
    · have hbnd : |E n| ≤ C :=
        single_le_sum (f := fun i => |E i|) (fun i _ => abs_nonneg _)
          (mem_range.mpr (Nat.lt_succ_of_le hn))
      calc
        s * E n ≤ |s * E n| := le_abs_self _
        _ = |E n| := by rw [abs_mul, hs, one_mul]
        _ ≤ C := hbnd
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · obtain ⟨m, _, hm, hstep⟩ := hN n (by omega) s hs
      have hprev := ih m (by omega)
      dsimp only [E] at hprev ⊢
      linarith only [hprev, hstep]
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (ε/2))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn' : (K : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2 : (0 : ℝ) < (n : ℝ)^2 := by nlinarith
  have hc : C < (n : ℝ)^2 * (ε/2) := by
    apply (div_lt_iff₀ (half_pos he)).mp
    exact lt_of_lt_of_le (lt_of_lt_of_le hK hn') (by nlinarith only [h1, sq_nonneg ((n : ℝ)-1)])
  have hsmall : |E n| < ε * (n : ℝ)^2 := by
    rw [abs_lt]
    constructor <;> linarith only [bound 1 (by norm_num) n, bound (-1) (by norm_num) n, hc]
  have heq : S n / (n : ℝ)^2 - c = E n / (n : ℝ)^2 := by
    change S n / (n : ℝ)^2 - c = (S n - c * (n : ℝ)^2) / (n : ℝ)^2
    rw [sub_div, mul_div_cancel_right₀ _ hn2.ne']
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hn2]
  exact (div_lt_iff₀ hn2).mpr hsmall


-- The graph of the partial sums lies above every supporting line.
lemma support_sum {a : ℕ → ℝ} (ha : Monotone a) (n m : ℕ) :
    ((m : ℝ) - n) * a n ≤ (∑ i ∈ range m, a i) - ∑ i ∈ range n, a i := by
  let g : ℕ → ℝ := fun i => a i - a n
  have h : (∑ i ∈ range n, g i) ≤ ∑ i ∈ range m, g i := by
    rcases le_total n m with h | h
    · rw [← sum_range_add_sum_Ico g h]
      exact le_add_of_nonneg_right (sum_nonneg fun i hi =>
        sub_nonneg.mpr (ha (mem_Ico.mp hi).1))
    · rw [← sum_range_add_sum_Ico g h]
      exact add_le_of_nonpos_right (sum_nonpos fun i hi =>
        sub_nonpos.mpr (ha (mem_Ico.mp hi).2.le))
  simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h
  linarith

-- A quadratic asymptotic for the sums determines the linear asymptotic
-- of a monotone sequence, with no error rate in the hypothesis.
set_option maxHeartbeats 1000000 in
lemma recover_slope {a : ℕ → ℝ} (ha : Monotone a) {c : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, a i) / (n : ℝ)^2) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => a n / n) atTop (𝓝 (2*c)) := by
  let S : ℕ → ℝ := fun n => ∑ i ∈ range n, a i
  have cut (t z : ℝ) (ht : 0 < t) (hz : c*t^2 - c < (t-1)*z) :
      ∀ᶠ n : ℕ in atTop, ((⌊t * (n : ℝ)⌋₊ : ℝ) / n - 1) * (a n / n) <
        ((⌊t * (n : ℝ)⌋₊ : ℝ) / n - 1) * z := by
    let m : ℕ → ℕ := fun n => ⌊t * (n : ℝ)⌋₊
    have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop t ht
    have hr : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
    have hs' : Tendsto (fun n : ℕ => S (m n) / (n : ℝ)^2) atTop (𝓝 (c*t^2)) := by
      refine ((hs.comp hm).mul (hr.pow 2)).congr' ?_
      filter_upwards [hm.eventually (eventually_gt_atTop 0),
        eventually_gt_atTop (0 : ℕ)] with n hn hn'
      change S (m n) / (m n : ℝ)^2 * ((m n : ℝ) / n)^2 = _
      have hmn : (0 : ℝ) < m n := by exact_mod_cast hn
      have hnn : (0 : ℝ) < n := by exact_mod_cast hn'
      field_simp <;> ring
    have hu : Tendsto (fun n : ℕ => ((m n : ℝ) / n - 1) * z) atTop (𝓝 ((t-1)*z)) :=
      (hr.sub tendsto_const_nhds).mul tendsto_const_nhds
    obtain ⟨b, hb, hb'⟩ := exists_between hz
    filter_upwards [(hs'.sub hs).eventually (Iio_mem_nhds hb),
      hu.eventually (Ioi_mem_nhds hb'), eventually_gt_atTop (0 : ℕ)] with n h h' hn
    change S (m n) / (n : ℝ)^2 - S n / (n : ℝ)^2 < b at h
    change b < ((m n : ℝ) / n - 1) * z at h'
    refine lt_of_le_of_lt ?_ (h.trans h')
    have hnn : (0 : ℝ) < n := by exact_mod_cast hn
    change ((m n : ℝ) / n - 1) * (a n / n) ≤ S (m n) / (n : ℝ)^2 - S n / (n : ℝ)^2
    rw [← sub_div]
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ)^2)).mpr
    calc
      _ = ((m n : ℝ) - n) * a n := by field_simp <;> ring
      _ ≤ _ := support_sum ha n (m n)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min zero_lt_one (div_pos he hc))
  have hd1 := (lt_min_iff.mp hd').1
  have hdc := (lt_div_iff₀ hc).mp (lt_min_iff.mp hd').2
  have high := cut (1+d) (2*c+ε) (by linarith) (by
    nlinarith [mul_lt_mul_of_pos_left hdc hd])
  have low := cut (1-d) (2*c-ε) (by linarith) (by
    nlinarith [mul_lt_mul_of_pos_left hdc hd])
  have ratio (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n : ℕ => (⌊t * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [high, low,
    (ratio (1+d) (by linarith)).eventually (Ioi_mem_nhds (show (1:ℝ) < 1+d by linarith)),
    (ratio (1-d) (by linarith)).eventually (Iio_mem_nhds (show (1:ℝ)-d < 1 by linarith))]
    with n hu hl hu' hl'
  change (1 : ℝ) < (⌊(1+d) * (n : ℝ)⌋₊ : ℝ) / n at hu'
  change (⌊(1-d) * (n : ℝ)⌋₊ : ℝ) / n < 1 at hl'
  have h₁ : a n / n < 2*c + ε := by
    by_contra! h
    exact (not_le_of_gt hu) (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu'.le))
  have h₂ : 2*c - ε < a n / n := by
    by_contra! h
    exact (not_le_of_gt hl) (mul_le_mul_of_nonpos_left h (sub_nonpos.mpr (le_of_lt hl')))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

-- Bounds for products of consecutive diagonal Ramsey numbers. For each
-- right endpoint the upper and lower bounds may use DIFFERENT left
-- endpoints in its middle third. Neither a fixed ratio nor a rate is needed.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ s : ℝ, |s| = 1 → ∃ m : ℕ, n ≤ 3*m ∧ 3*m ≤ 2*n ∧
      s * ((∑ j ∈ range n, Real.log (SimpleGraph.diagonalRamsey j : ℝ)) -
           (∑ j ∈ range m, Real.log (SimpleGraph.diagonalRamsey j : ℝ)) -
           c * ((n : ℝ)^2 - (m : ℝ)^2)) ≤ ε * ((n : ℝ)^2 - (m : ℝ)^2)

def H2 : Prop :=
  Monotone (fun j : ℕ => Real.log (SimpleGraph.diagonalRamsey j : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1_H2_R1.H1 := by
  unfold H1 H2
  rintro ⟨c, hc, hs⟩ ha
  have h := recover_slope ha hc (block_limit (fun n => ∑ j ∈ range n, Real.log (SimpleGraph.diagonalRamsey j : ℝ)) c hs)
  have hp : 0 < 2*c := by positivity
  refine ⟨Real.exp (2*c), Real.one_lt_exp_iff.mpr hp, ?_⟩
  refine (Real.continuous_exp.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [h.eventually (Ioi_mem_nhds hp)] with n hn
  have hpos : 0 < (SimpleGraph.diagonalRamsey n : ℝ) := by
    by_contra! hle
    have hz := le_antisymm hle (Nat.cast_nonneg _)
    change 0 < Real.log (SimpleGraph.diagonalRamsey n : ℝ) / n at hn
    simp [hz] at hn
  change Real.exp (Real.log (SimpleGraph.diagonalRamsey n : ℝ) / n) = _
  rw [Real.rpow_def_of_pos hpos, mul_one_div]

end OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R2
