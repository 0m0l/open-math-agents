import OMAStatements.S_mo_395813
import Mathlib

open Metric

lemma P395813.gen {X : Type*} [PseudoMetricSpace X] [ProperSpace X] (c : ℕ → X) (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n) (h : ∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) :
    (⋂ n, closedBall (c n) (r n)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ h
    (fun n => nonempty_closedBall.2 (hr n)) (isCompact_closedBall _ _) (fun _ => isClosed_closedBall)

theorem OMA.solution : type_of% @OMA.S_mo_395813.main := by
  refine ⟨fun c r hr h => P395813.gen c r hr h, fun c r hr h => P395813.gen c r hr h, ?_⟩
  intro H
  have hc : ∀ n : ℕ, ∃ q : ℚ, |(q : ℝ) - Real.sqrt 2| < (1 / 2 : ℝ) ^ (n + 2) := fun n => by
    have hp := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 2)
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn
      (show Real.sqrt 2 - (1 / 2 : ℝ) ^ (n + 2) < Real.sqrt 2 + (1 / 2) ^ (n + 2) by linarith)
    exact ⟨q, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  choose c hc using hc
  have hsub : ∀ n, closedBall (c (n + 1)) ((1 / 2 : ℝ) ^ (n + 1)) ⊆ closedBall (c n) ((1 / 2 : ℝ) ^ n) := by
    intro n x hx
    simp only [Metric.mem_closedBall, Rat.dist_eq] at hx ⊢
    have h1 := hc n
    have h2 := hc (n + 1)
    have hp := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
    have t1 := abs_sub_le (x : ℝ) (c (n + 1)) (c n)
    have t2 := abs_sub_le (c (n + 1) : ℝ) (Real.sqrt 2) (c n)
    have t3 : |Real.sqrt 2 - (c n : ℝ)| = |(c n : ℝ) - Real.sqrt 2| := abs_sub_comm _ _
    have e1 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
    have e2 : (1 / 2 : ℝ) ^ (n + 1 + 2) = (1 / 2) ^ n * (1 / 8) := by
      ring
    have e3 : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2) ^ n * (1 / 4) := by rw [pow_add]; norm_num
    rw [e1] at hx
    rw [e2] at h2
    rw [e3] at h1
    linarith
  obtain ⟨q, hq⟩ := H c (fun n => (1 / 2 : ℝ) ^ n) (fun n => by positivity) hsub
  simp only [Set.mem_iInter, Metric.mem_closedBall, Rat.dist_eq] at hq
  have hall : ∀ n : ℕ, |(q : ℝ) - Real.sqrt 2| ≤ 2 * (1 / 2 : ℝ) ^ n := fun n => by
    have h1 := hq n
    have h2 := hc n
    have hp := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
    calc |(q : ℝ) - Real.sqrt 2| ≤ |(q : ℝ) - c n| + |(c n : ℝ) - Real.sqrt 2| := abs_sub_le _ _ _
      _ ≤ (1 / 2) ^ n + (1 / 2) ^ (n + 2) := add_le_add h1 h2.le
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := by rw [pow_add]; nlinarith
  have heq : (q : ℝ) = Real.sqrt 2 := by
    by_contra hne
    have hd : 0 < |(q : ℝ) - Real.sqrt 2| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < |(q : ℝ) - Real.sqrt 2| / 2 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have := hall n
    linarith
  exact irrational_sqrt_two ⟨q, heq⟩
