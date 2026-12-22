import OMAStatements.S_mo_366975
import Mathlib

open OMA.S_mo_366975 in
theorem OMA.solution : type_of% @OMA.S_mo_366975.main := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  set c := ε / 10 with hc
  have hc0 : 0 < c := by positivity
  have mem : ∀ t x y : ℝ, |t| ≤ 5*c → |x| ≤ 5*c → |y| ≤ 5*c → ((t, x, y) : Minkowski) ∈ U := by
    intro t x y ht hx hy
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    have : 5*c < ε := by rw [hc]; linarith
    simp only [max_lt_iff]; exact ⟨by linarith, by linarith, by linarith⟩
  have h3 : |3*c| ≤ 5*c := by rw [abs_of_pos (by linarith)]; linarith
  have h3' : |-(3*c)| ≤ 5*c := by rw [abs_neg]; exact h3
  have h4 : |4*c| ≤ 5*c := by rw [abs_of_pos (by linarith)]; linarith
  have h5 : |5*c| ≤ 5*c := by rw [abs_of_pos (by linarith)]
  have h0 : |(0:ℝ)| ≤ 5*c := by simp; linarith
  refine ⟨(0, -(3*c), 0), mem _ _ _ h0 h3' h0, (0, 3*c, 0), mem _ _ _ h0 h3 h0,
    ⟨(5*c, 0, 4*c), mem _ _ _ h5 h0 h4, ⟨by simp; linarith, by simp; nlinarith⟩,
      ⟨by simp; linarith, by simp; nlinarith⟩⟩, ?_⟩
  rintro ⟨⟨t, x, y⟩, -, ⟨hp1, hp2⟩, ⟨hq1, hq2⟩, hmin⟩
  obtain ⟨hj1, hj2⟩ := hmin (3*c, 0, 0) (mem _ _ _ h3 h0 h0)
    ⟨by simp; linarith, by simp <;> nlinarith⟩ ⟨by simp; linarith, by simp⟩
  obtain ⟨hr1, hr2⟩ := hmin (5*c, 0, 4*c) (mem _ _ _ h5 h0 h4)
    ⟨by simp; linarith, by simp <;> nlinarith⟩ ⟨by simp; linarith, by simp <;> nlinarith⟩
  simp only at hp1 hp2 hq1 hq2 hj1 hj2 hr1 hr2
  have ht : t = 3*c := by nlinarith
  subst ht
  have hx : x = 0 := by nlinarith
  have hy : y = 0 := by nlinarith
  subst hx hy
  nlinarith
