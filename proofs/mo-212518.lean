import OMAStatements.S_mo_212518
import Mathlib

open Filter Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by
  intro P h0 h1 hrec
  have hdeg : ∀ n, (P n).natDegree ≤ 3 * n + 2 ∧ (P (n + 1)).natDegree ≤ 3 * (n + 1) + 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [h0], ?_⟩
      rw [h1]
      refine (natDegree_add_le _ _).trans ?_
      simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
        have := ih.2
        omega
      · refine natDegree_mul_le.trans ?_
        have : (Polynomial.X ^ 3 - Polynomial.X : ℝ[X]).natDegree ≤ 3 := (natDegree_sub_le _ _).trans (by simp)
        have := ih.1
        omega
  rintro ⟨f, hf⟩
  have hev := hf.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpa
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hpb
  have := hab (hN N le_rfl) (hM (max M (3 * N + 3)) (le_max_left _ _))
  have hc : (P N).coeff (max M (3 * N + 3)) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have := (hdeg N).1
    omega
  rw [hc, zero_div, Real.dist_eq] at this
  norm_num at this
