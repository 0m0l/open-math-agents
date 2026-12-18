import OMAStatements.S_mo_300150
import Mathlib

theorem HDid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y a b : E) :
    ‖y - a‖ ^ 2 - ‖y - b‖ ^ 2 = (‖x - a‖ ^ 2 - ‖x - b‖ ^ 2) - 2 * inner ℝ (y - x) (a - b) := by
  have h1 : y - a = (y - x) + (x - a) := by abel
  have h2 : y - b = (y - x) + (x - b) := by abel
  rw [h1, h2, norm_add_sq_real, norm_add_sq_real]
  have h3 : inner ℝ (y - x) (a - b) = inner ℝ (y - x) (x - b) - inner ℝ (y - x) (x - a) := by
    rw [← inner_sub_right]; congr 1; abel
  rw [h3]
  ring

theorem Hcell {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    (p : ι → E) (i : ι) (y : E) :
    y ∈ OMA.S_mo_300150.voronoiCell p i ↔ ∀ j, 0 ≤ ‖y - p j‖ ^ 2 - ‖y - p i‖ ^ 2 := by
  unfold OMA.S_mo_300150.voronoiCell
  simp only [Set.mem_setOf_eq, dist_eq_norm, sub_nonneg]
  apply forall_congr'
  intro j
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

theorem OMA.solution : type_of% @OMA.S_mo_300150.main := by
  intro E _ _ ι _ _ p i x hsep hx hne
  set f : ι → ℝ := fun j => (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / (2 * ‖p j - p i‖) with hf
  set m := Finset.inf' (Finset.univ.erase i) hne f with hm
  set C := OMA.S_mo_300150.voronoiCell p i with hC
  have hpos : ∀ j, j ≠ i → 0 < ‖p j - p i‖ := fun j hj => norm_pos_iff.mpr (sub_ne_zero.mpr (hsep j hj))
  have hxc := (Hcell p i x).mp hx
  have hfj : ∀ j, j ≠ i → 2 * m * ‖p j - p i‖ ≤ ‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2 := by
    intro j hj
    have h1 : m ≤ f j := Finset.inf'_le f (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have h2 := hpos j hj
    rw [hf, le_div_iff₀ (by positivity)] at h1
    linarith
  have hm0 : 0 ≤ m := by
    apply Finset.le_inf'
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    exact div_nonneg (hxc j) (by have := hpos j hj'; positivity)
  -- the closed ball of radius m around x lies in C
  have hball : ∀ y, ‖y - x‖ ≤ m → y ∈ C := by
    intro y hy
    rw [hC, Hcell]
    intro j
    by_cases hj : j = i
    · subst hj; simp
    rw [HDid x y (p j) (p i)]
    have h1 := real_inner_le_norm (y - x) (p j - p i)
    have h2 := hfj j hj
    have h3 : ‖y - x‖ * ‖p j - p i‖ ≤ m * ‖p j - p i‖ :=
      mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    linarith
  obtain ⟨js, hjs, hjsm⟩ := Finset.exists_mem_eq_inf' hne f
  have hjsi : js ≠ i := (Finset.mem_erase.mp hjs).1
  set u := p js - p i with hu
  have hupos : 0 < ‖u‖ := hpos js hjsi
  set e : E := (1 / ‖u‖) • u with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have heu : inner ℝ e u = ‖u‖ := by
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hDjs : ‖x - p js‖ ^ 2 - ‖x - p i‖ ^ 2 = 2 * m * ‖u‖ := by
    rw [← hm] at hjsm
    rw [hjsm, hf]
    simp only
    rw [← hu]
    field_simp
  set y := x + m • e with hy
  have hyx : ‖y - x‖ = m := by
    rw [hy, add_sub_cancel_left, norm_smul, hen, mul_one, Real.norm_eq_abs, abs_of_nonneg hm0]
  have hyC : y ∈ C := hball y hyx.le
  have hyfront : y ∈ frontier C := by
    rw [frontier]
    refine ⟨subset_closure hyC, fun hint => ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hsub⟩ := hint
    set y' := y + (ε / 2) • e with hy'
    have hy'm : y' ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, hy', add_sub_cancel_left, norm_smul, hen, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hy'C := (Hcell p i y').mp (hsub hy'm) js
    rw [HDid x y' (p js) (p i), hDjs] at hy'C
    have : y' - x = (m + ε / 2) • e := by rw [hy', hy, add_smul]; abel
    rw [this, real_inner_smul_left, heu] at hy'C
    nlinarith
  have hfne : (frontier C).Nonempty := ⟨y, hyfront⟩
  apply le_antisymm
  · calc Metric.infDist x (frontier C) ≤ dist x y := Metric.infDist_le_dist_of_mem hyfront
      _ = m := by rw [dist_comm, dist_eq_norm, hyx]
  · rw [Metric.le_infDist hfne]
    intro z hz
    by_contra hlt
    push Not at hlt
    have hzint : z ∈ interior C := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨m - dist x z, by linarith, fun w hw => hball w ?_⟩
      rw [Metric.mem_ball] at hw
      have := dist_triangle w z x
      rw [← dist_eq_norm, dist_comm z x] at *
      linarith
    exact hz.2 hzint
