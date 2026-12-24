import OMAStatements.S_arxiv_2406_05635
import Mathlib

open OMA.S_arxiv_2406_05635

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2406_05635.main) := by
  intro hmain
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hcomp : IsCompact Ω := isCompact_closedBall 0 1
  have hconv : Convex ℝ Ω := convex_closedBall 0 1
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (by simp)
  have hrad : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → radialFn Ω ξ = 1 := by
    intro ξ hξ
    have hset : {c : ℝ | 0 < c ∧ c • ξ ∈ Ω} = Set.Ioc 0 1 := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Ω, Metric.mem_closedBall, dist_zero_right,
        norm_smul, Real.norm_eq_abs, hξ, mul_one]
      constructor
      · rintro ⟨hc, habs⟩
        exact ⟨hc, (abs_le.mp habs).2⟩
      · rintro ⟨hc, hle⟩
        exact ⟨hc, abs_le.mpr ⟨by linarith, hle⟩⟩
    unfold radialFn
    rw [hset]
    exact csSup_Ioc zero_lt_one
  have hsup : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → supportFn Ω x = 1 := by
    intro x hx
    unfold supportFn
    apply le_antisymm
    · apply csSup_le
      · refine ⟨inner ℝ x x, x, ?_, rfl⟩
        simp [Ω, Metric.mem_closedBall, dist_zero_right, hx]
      · rintro r ⟨y, hy, rfl⟩
        have hy' : ‖y‖ ≤ 1 := by simpa [Ω, Metric.mem_closedBall, dist_zero_right] using hy
        calc
          inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
          _ = ‖y‖ := by rw [hx, one_mul]
          _ ≤ 1 := hy'
    · apply le_csSup
      · refine ⟨1, ?_⟩
        rintro r ⟨y, hy, rfl⟩
        have hy' : ‖y‖ ≤ 1 := by simpa [Ω, Metric.mem_closedBall, dist_zero_right] using hy
        calc
          inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
          _ = ‖y‖ := by rw [hx, one_mul]
          _ ≤ 1 := hy'
      · refine ⟨x, ?_, ?_⟩
        · simp [Ω, Metric.mem_closedBall, dist_zero_right, hx]
        · rw [real_inner_self_eq_norm_sq, hx]
          norm_num
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by
    simp [e]
  have hne : ‖-e‖ = 1 := by
    simpa [norm_neg] using he
  have hres := hmain 2 (le_refl 2) Ω hcomp hconv h0 e e he he
    (fun x hx => by rw [hsup x hx, hsup e he])
    (fun ξ hξ => by rw [hrad e he, hrad ξ hξ])
  have h4 := hres.2.2.2 (-e) hne
  rw [hrad (-e) hne, hrad e he, inner_neg_left, real_inner_self_eq_norm_sq, he] at h4
  norm_num at h4
