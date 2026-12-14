import OMAStatements.S_mo_438626
import Mathlib

open OMA.S_mo_438626 Metric

private abbrev E := EuclideanSpace ℝ (Fin 2)

private lemma sqn (p : E) : ‖p‖^2 = (p 0)^2 + (p 1)^2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]

private lemma outer (p : E) (hp : p ∈ T) : ‖p‖ ≤ 2 := by
  obtain ⟨a,b,c⟩ := hp
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have d := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)
  nlinarith [sqn p, mul_nonneg (show 0 ≤ 2-p 1 by linarith) (show 0 ≤ p 1+1 by linarith), mul_nonneg (show 0 ≤ p 1+1 by linarith) (show 0 ≤ 2-p 1 by linarith), congrArg (fun x : ℝ => x*(p 0)^2) h]

private lemma inner (p : E) (hp : ‖p‖ ≤ 1) : p ∈ T := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have s : (p 0)^2+(p 1)^2 ≤ 1 := by nlinarith [sqn p, norm_nonneg p]
  change -1 ≤ p 1 ∧ _ ∧ _
  constructor
  · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1+1)]
  constructor <;> nlinarith [sq_nonneg (p 0-Real.sqrt 3*p 1), sq_nonneg (p 0+Real.sqrt 3*p 1), congrArg (fun x : ℝ => x*(p 1)^2) h, congrArg (fun x : ℝ => x*(p 0)^2) h, sq_nonneg (Real.sqrt 3*p 0+p 1-2), sq_nonneg (- (Real.sqrt 3*p 0)+p 1-2)]

private lemma inside (p : E) (hp : ‖p‖ ≤ 1) : p ∈ T := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have s : (p 0)^2+(p 1)^2 ≤ 1 := by nlinarith [sqn p, norm_nonneg p]
  change -1 ≤ p 1 ∧ _ ∧ _
  constructor
  · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1+1)]
  constructor <;> nlinarith [sq_nonneg (p 0-Real.sqrt 3*p 1), sq_nonneg (p 0+Real.sqrt 3*p 1), congrArg (fun x : ℝ => x*(p 1)^2) h, congrArg (fun x : ℝ => x*(p 0)^2) h, sq_nonneg (Real.sqrt 3*p 0+p 1-2), sq_nonneg (- (Real.sqrt 3*p 0)+p 1-2)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438626.main) := by
  intro h
  have one_sub_smul (c : ℝ) (x : E) : (1-c) • x = x-c • x := by simp [sub_smul]
  have upper : hausdorffDist T (closedBall 0 (3/2)) ≤ 1/2 := by
    apply hausdorffDist_le_of_mem_dist (by norm_num)
    · intro p hp
      have H := outer p hp
      refine ⟨(3/4 : ℝ) • p, ?_, ?_⟩
      · simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]; norm_num; linarith
      · rw [dist_eq_norm, ← one_sub_smul, norm_smul]; norm_num; linarith
    · intro p hp
      simp only [mem_closedBall, dist_zero_right] at hp
      refine ⟨(2/3 : ℝ) • p, inside _ ?_, ?_⟩
      · rw [norm_smul]; norm_num; linarith
      · rw [dist_eq_norm, ← one_sub_smul, norm_smul]; norm_num; linarith
  have hr : ρ₀ = (1+Real.sqrt 3)/2 := by
    unfold ρ₀
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  have hr0 : 0 ≤ ρ₀ := by rw [hr]; positivity
  let v : E := EuclideanSpace.single 1 2
  have hv : v ∈ T := by norm_num [T,v,EuclideanSpace.single_apply]
  have hn : ‖v‖ = 2 := by norm_num [v,EuclideanSpace.norm_single]
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨v,hv⟩ (nonempty_closedBall.mpr hr0 : (closedBall (0:E) ρ₀).Nonempty) (isBounded_closedBall.subset (show T ⊆ closedBall 0 2 from fun p hp => by simpa using outer p hp)) isBounded_closedBall
  have H := (h (3/2) (by norm_num)).trans upper
  have lt : hausdorffDist T (closedBall 0 ρ₀) < 2-ρ₀ := by rw [hr] at *; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hv lt fin
  simp only [mem_closedBall, dist_zero_right] at hy
  have := dist_triangle v y 0
  simp only [dist_zero_right, hn] at this
  linarith
