import OMAStatements.S_mo_474121
import Mathlib

open Set OMA.S_mo_474121

lemma son18_norm_eq {d : ℕ} (v : Fin d → ℝ) :
    Real.sqrt (oneNormSq v) = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [oneNormSq]

lemma son18_l1 {d : ℕ} (p : Fin d → ℝ) (s t : ℝ) (x y : Fin d → ℝ) :
    levelOne p (s • x + t • y) = s • levelOne p x + t • levelOne p y := by
  funext i
  simp [levelOne]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  refine ⟨fun d p => ⟨?_, ?_⟩, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht hst
    simp only [smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [son18_l1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ ≤ |s * levelOne p x i| + |t * levelOne p y i| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht hst
    simp only [smul_eq_mul]
    rw [son18_l1, son18_norm_eq, son18_norm_eq, son18_norm_eq]
    have e : (WithLp.toLp 2 (s • levelOne p x + t • levelOne p y) : EuclideanSpace ℝ (Fin d))
        = s • (WithLp.toLp 2 (levelOne p x) : EuclideanSpace ℝ (Fin d))
          + t • (WithLp.toLp 2 (levelOne p y) : EuclideanSpace ℝ (Fin d)) := by
      ext i; simp
    rw [e]
    calc _ ≤ ‖s • (WithLp.toLp 2 (levelOne p x) : EuclideanSpace ℝ (Fin d))‖
          + ‖t • (WithLp.toLp 2 (levelOne p y) : EuclideanSpace ℝ (Fin d))‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  · refine ⟨![![1, 0], ![0, 1], ![-1, 0], ![0, -1]], ?_, ?_⟩
    · intro h
      have := h.2 (Set.mem_univ (![1, 0] : Fin 2 → ℝ)) (Set.mem_univ (![0, 1] : Fin 2 → ℝ))
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      simp [levelTwo, Fin.sum_univ_succ, Finset.sum_filter, Fin.sum_univ_four] at this
      norm_num at this
    · intro h
      have := h.2 (Set.mem_univ (![1, 0] : Fin 2 → ℝ)) (Set.mem_univ (![0, 1] : Fin 2 → ℝ))
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      simp [levelTwo, twoNormSq, Fin.sum_univ_succ, Finset.sum_filter, Fin.sum_univ_four] at this
      norm_num at this
      have h8 : (0:ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
      linarith
