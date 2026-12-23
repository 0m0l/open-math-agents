import OMAStatements.S_mo_130149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_130149.main := by
  intro X _ _ Y hY hne q r hr hq
  letI i1 : SeminormedAddCommGroup X := q.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI i2 : NormedSpace ℝ X := { (inferInstance : Module ℝ X) with
    norm_smul_le := fun a x => (map_smul_eq_mul q a x).le }
  have hopen : IsOpen (q.ball 0 r) := by
    rw [Seminorm.ball_eq_metric]; exact Metric.isOpen_ball
  have hdisj : Disjoint (q.ball 0 r) Y := by
    rw [Set.disjoint_left]
    intro a ha haY
    rw [Seminorm.mem_ball_zero] at ha
    linarith [hq a haY]
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_open (q.convex_ball 0 r) hopen hY hdisj
  have h0 : f 0 < u := hfu 0 (Seminorm.mem_ball_self (p := q) hr)
  rw [map_zero] at h0
  obtain ⟨y0, hy0⟩ := hne
  refine ⟨f.toLinearMap, ?_, fun y hy => ?_⟩
  · intro hf
    have := hu y0 hy0
    have h2 : f y0 = 0 := by
      have := congrArg (fun g : X →ₗ[ℝ] ℝ => g y0) hf
      simpa using this
    linarith
  · have := hu y hy
    show 0 ≤ f y
    linarith
