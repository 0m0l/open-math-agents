import OMAStatements.S_mo_166285
import Mathlib

namespace OMA.Aux166285

open Filter
open scoped Topology
open OMA.S_mo_166285

lemma radius_spec (a : ℕ → ℝ) (n : ℕ) :
    ∀ k > n, |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
  classical
  unfold radius
  have hne : ((Finset.range (n + 1)).filter fun (r : ℕ) =>
      ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩⟩
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  obtain ⟨i, hi, hi2⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hi2]
  exact (Finset.mem_filter.mp hi).2

lemma le_radius (a : ℕ → ℝ) (n r : ℕ) (hr : r ≤ n)
    (h : ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1) : r ≤ radius a n := by
  classical
  unfold radius
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), h⟩)

lemma radius_tendsto (a : ℕ → ℝ) (hs : ∀ x : ℝ, Summable fun k => a k * x ^ k) :
    Tendsto (radius a) atTop atTop := by
  rw [tendsto_atTop]
  intro R
  have ht := (hs (2 * (R : ℝ))).tendsto_atTop_zero
  have hev := ht.eventually (Metric.ball_mem_nhds 0 one_pos)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [eventually_atTop]
  refine ⟨max R N, fun n hn => ?_⟩
  apply le_radius a n R (le_trans (le_max_left _ _) hn)
  intro k hk
  have hk2 : N ≤ k := le_trans (le_trans (le_max_right _ _) hn) hk.le
  have h1 := hN k hk2
  rw [Real.dist_eq, sub_zero, abs_mul, abs_pow] at h1
  have h2 : |2 * (R : ℝ)| = 2 * (R : ℝ) := abs_of_nonneg (by positivity)
  rw [h2] at h1
  exact h1.le

lemma tail_bound (a : ℕ → ℝ) (hs : ∀ x : ℝ, Summable fun k => a k * x ^ k) (n : ℕ) :
    ‖(∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hsplit := (hs (radius a n : ℝ)).sum_add_tsum_nat_add (n + 1)
  have e : (∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n
      = ∑' i, a (i + (n + 1)) * (radius a n : ℝ) ^ (i + (n + 1)) := by
    unfold approximation
    rw [← hsplit]
    ring
  rw [e]
  have hg : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ i)
      ((1 / 2 : ℝ) ^ (n + 1) * 2) := hasSum_geometric_two.mul_left _
  have hb := tsum_of_norm_bounded hg
    (f := fun i => a (i + (n + 1)) * (radius a n : ℝ) ^ (i + (n + 1)))
    (by
      intro i
      have hspec := radius_spec a n (i + (n + 1)) (by omega)
      rw [mul_pow] at hspec
      have hrr : (0 : ℝ) ≤ (radius a n : ℝ) := Nat.cast_nonneg _
      have e1 : ‖a (i + (n + 1)) * (radius a n : ℝ) ^ (i + (n + 1))‖
          = |a (i + (n + 1))| * (radius a n : ℝ) ^ (i + (n + 1)) := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hrr]
      have e2 : (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ i = 1 / 2 ^ (i + (n + 1)) := by
        rw [← pow_add, one_div_pow, add_comm]
      have h2pos : (0 : ℝ) < 2 ^ (i + (n + 1)) := by positivity
      show ‖a (i + (n + 1)) * (radius a n : ℝ) ^ (i + (n + 1))‖
        ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ i
      rw [e1, e2, le_div_iff₀ h2pos]
      have e3 : |a (i + (n + 1))| * (radius a n : ℝ) ^ (i + (n + 1)) * 2 ^ (i + (n + 1))
          = |a (i + (n + 1))| * (2 ^ (i + (n + 1)) * (radius a n : ℝ) ^ (i + (n + 1))) := by
        ring
      rw [e3]
      exact hspec)
  calc ‖∑' i, a (i + (n + 1)) * (radius a n : ℝ) ^ (i + (n + 1))‖
      ≤ (1 / 2 : ℝ) ^ (n + 1) * 2 := hb
    _ = (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      ring

end OMA.Aux166285

theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hs hf
  have hrad := OMA.Aux166285.radius_tendsto a hs
  have h1 : Filter.Tendsto (fun n => ∑' k, a k * (OMA.S_mo_166285.radius a n : ℝ) ^ k)
      Filter.atTop (nhds L) := hf.comp (tendsto_natCast_atTop_atTop.comp hrad)
  have h3 : Filter.Tendsto (fun n => (∑' k, a k * (OMA.S_mo_166285.radius a n : ℝ) ^ k)
      - OMA.S_mo_166285.approximation a n) Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun n => OMA.Aux166285.tail_bound a hs n)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h4 := h1.sub h3
  simpa using h4
