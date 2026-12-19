import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1
import Mathlib

namespace E390H1

lemma key (A B j k m ε : ℝ) (hj : 0 < j) (hk : 0 < k) (hm : 0 < m) (hmε : 1 / m < ε)
    (h : m * |A * k - B * j| ≤ j * k) : |B / k - A / j| < ε := by
  have hjk : 0 < j * k := mul_pos hj hk
  have e : B / k - A / j = -(A * k - B * j) / (j * k) := by
    field_simp
    try ring
  rw [e, abs_div, abs_neg, abs_of_pos hjk, div_lt_iff₀ hjk]
  have h1 : |A * k - B * j| ≤ j * k / m := by
    rw [le_div_iff₀ hm]
    linarith
  have h2 : j * k / m < ε * (j * k) := by
    rw [div_eq_mul_one_div]
    rw [mul_comm ε]
    exact mul_lt_mul_of_pos_left hmε hjk
  linarith

end E390H1

open E390H1 in
theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R1.H1 := by
  intro hyp
  have hc : CauchySeq (fun n : ℕ => ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN2, hN⟩ := hyp (k + 1) (by omega)
    refine ⟨N, fun n hn => ?_⟩
    have h := hN N n le_rfl hn
    push_cast at h
    try dsimp only
    rw [Real.dist_eq, div_div_eq_mul_div, div_div_eq_mul_div]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact key _ _ (N : ℝ) (n : ℝ) ((k : ℝ) + 1) ε hN0 hn0 (by positivity) hk h
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨L, hL⟩
