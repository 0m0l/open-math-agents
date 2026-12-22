import OMAStatements.S_arxiv_2505_24387
import Mathlib

open OMA.S_arxiv_2505_24387

private lemma step {ρ c r : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r) :
    c / r ^ 2 < (8 * ρ ^ 2 - 16 * ρ ^ 2 * r ^ 2 + 8 * r ^ 4) / (r ^ 4 * (1 - ρ ^ 2)) ↔
      c * r ^ 2 * (1 - ρ ^ 2) < 8 * ρ ^ 2 - 16 * ρ ^ 2 * r ^ 2 + 8 * r ^ 4 := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hr2 : 0 < r ^ 2 := by positivity
  rw [div_lt_div_iff₀ hr2 (by positivity)]
  have e : c * (r ^ 4 * (1 - ρ ^ 2)) = r ^ 2 * (c * r ^ 2 * (1 - ρ ^ 2)) := by ring
  rw [e]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hr2.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hr2]

private lemma gen {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc0 : 0 < c) (hc1 : c < 16) :
    Cond ρ c ↔ 16 * ρ ^ 2 + c * (1 - ρ ^ 2) < 16 * ρ := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  set m := 16 * ρ ^ 2 + c * (1 - ρ ^ 2) with hm
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hm0 : 0 ≤ m / 16 := by positivity
    have hlo : ρ ^ 2 < m / 16 := by nlinarith
    have hhi : m / 16 < 1 := by nlinarith
    set r := Real.sqrt (m / 16) with hrdef
    have hr2 : r ^ 2 = m / 16 := Real.sq_sqrt hm0
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ρ])
    have hρr : ρ < r := by nlinarith
    have hr1 : r < 1 := by nlinarith
    have := (step hρ0 hρ1 hr0).1 (h r hρr hr1)
    have hr4 : r ^ 4 = (m / 16) ^ 2 := by rw [← hr2]; ring
    rw [hr4, hr2] at this
    nlinarith
  · intro hlt r hρr hr1
    have hr0 : 0 < r := lt_trans hρ0 hρr
    rw [step hρ0 hρ1 hr0]
    have hm0 : 0 < m := by positivity
    nlinarith [sq_nonneg (r ^ 2 - m / 16), mul_pos (sub_pos.2 hlt) (add_pos (by positivity : (0:ℝ) < 16 * ρ) hm0)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_24387.main := by
  intro ρ h0 h1
  refine ⟨(gen h0 h1 one_pos (by norm_num)).trans ?_, (gen h0 h1 (by norm_num) (by norm_num)).trans ?_⟩
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
