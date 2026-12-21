import OMAStatements.S_mo_365457
import Mathlib

open OMA.S_mo_365457

theorem OMA_aux_angle_pi (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    comparisonAngle k a b (a + b) = Real.pi := by
  unfold OMA.S_mo_365457.comparisonAngle
  have h1 : 0 < Real.sinh (k * a) := Real.sinh_pos_iff.mpr (mul_pos hk ha)
  have h2 : 0 < Real.sinh (k * b) := Real.sinh_pos_iff.mpr (mul_pos hk hb)
  have h3 : (Real.cosh (k * a) * Real.cosh (k * b) - Real.cosh (k * (a + b))) /
      (Real.sinh (k * a) * Real.sinh (k * b)) = -1 := by
    rw [mul_add, Real.cosh_add, div_eq_iff (mul_pos h1 h2).ne']
    ring
  rw [h3, Real.arccos_neg_one]

theorem OMA_aux_angle_pos (k a c : ℝ) (hk : 0 < k) (ha : 0 < a) (hc : 0 < c) :
    0 < comparisonAngle k a a c := by
  unfold OMA.S_mo_365457.comparisonAngle
  rw [Real.arccos_pos]
  have h1 : 0 < Real.sinh (k * a) := Real.sinh_pos_iff.mpr (mul_pos hk ha)
  have h2 : 1 < Real.cosh (k * c) := Real.one_lt_cosh.mpr (mul_pos hk hc).ne'
  rw [div_lt_one (mul_pos h1 h1)]
  nlinarith [Real.cosh_sq (k * a)]

theorem OMA.solution : type_of% @OMA.S_mo_365457.main := by
  intro X _ B _ hB hk γ hγ h0 h1 t ht hBt
  obtain ⟨k, hk0, hcomp⟩ := hk
  have hΦ : Isometry (Subtype.val : B → X) := isometry_subtype_coe
  obtain ⟨L, hL⟩ : ∃ L, dist (γ 0) (γ 1) = L := ⟨_, rfl⟩
  have hγ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * L := by
    intro s hs t ht
    rw [← hL]
    exact hγ s hs t ht
  have e0t : dist (γ 0) (γ t) = t * L := by
    rw [hγ' 0 ⟨le_refl 0, zero_le_one⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have et1 : dist (γ t) (γ 1) = (1 - t) * L := by
    rw [hγ' t ht 1 ⟨zero_le_one, le_refl 1⟩, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
  have ht0 : t ≠ 0 := fun h => h0 (h ▸ hBt)
  have ht1 : t ≠ 1 := fun h => h1 (h ▸ hBt)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hLnn : 0 ≤ L := hL ▸ dist_nonneg
  have hLpos : 0 < L := by
    rcases hLnn.eq_or_lt with h | h
    · exfalso
      have h2 : dist (γ 0) (γ t) = 0 := by rw [e0t, ← h, mul_zero]
      rw [dist_eq_zero] at h2
      exact h0 (h2 ▸ hBt)
    · exact h
  have hLR : ∀ a b : X, dist (Metric.toGlueL hΦ hΦ a) (Metric.toGlueR hΦ hΦ b) =
      (⨅ c : B, dist a (c : X) + dist b (c : X)) + 0 := fun a b => rfl
  have hLL : ∀ a b : X, dist (Metric.toGlueL hΦ hΦ a) (Metric.toGlueL hΦ hΦ b) = dist a b :=
    fun a b => (Metric.toGlueL_isometry hΦ hΦ).dist_eq a b
  have hRR : ∀ a b : X, dist (Metric.toGlueR hΦ hΦ a) (Metric.toGlueR hΦ hΦ b) = dist a b :=
    fun a b => (Metric.toGlueR_isometry hΦ hΦ).dist_eq a b
  have hpR : Metric.toGlueL hΦ hΦ (γ t) = Metric.toGlueR hΦ hΦ (γ t) :=
    congrFun (Metric.toGlue_commute hΦ hΦ) ⟨γ t, hBt⟩
  have dpx : dist (Metric.toGlueL hΦ hΦ (γ t)) (Metric.toGlueL hΦ hΦ (γ 0)) = t * L := by
    rw [hLL, dist_comm, e0t]
  have dpy : dist (Metric.toGlueL hΦ hΦ (γ t)) (Metric.toGlueL hΦ hΦ (γ 1)) = (1 - t) * L := by
    rw [hLL, et1]
  have dpz : dist (Metric.toGlueL hΦ hΦ (γ t)) (Metric.toGlueR hΦ hΦ (γ 1)) = (1 - t) * L := by
    rw [hpR, hRR, et1]
  have dxy : dist (Metric.toGlueL hΦ hΦ (γ 0)) (Metric.toGlueL hΦ hΦ (γ 1)) =
      t * L + (1 - t) * L := by
    rw [hLL, hL]
    ring
  have dzx : dist (Metric.toGlueR hΦ hΦ (γ 1)) (Metric.toGlueL hΦ hΦ (γ 0)) =
      (1 - t) * L + t * L := by
    rw [dist_comm, hLR, add_zero]
    apply le_antisymm
    · have hbdd : BddBelow (Set.range fun c : B => dist (γ 0) (c : X) + dist (γ 1) (c : X)) :=
        ⟨0, by rintro _ ⟨c, rfl⟩; positivity⟩
      have h : (⨅ c : B, dist (γ 0) (c : X) + dist (γ 1) (c : X)) ≤
          dist (γ 0) (γ t) + dist (γ 1) (γ t) := ciInf_le hbdd ⟨γ t, hBt⟩
      have e1t : dist (γ 1) (γ t) = (1 - t) * L := by rw [dist_comm, et1]
      linarith [e0t, e1t]
    · apply le_ciInf
      intro c
      have h := dist_triangle (γ 0) (c : X) (γ 1)
      rw [hL] at h
      rw [dist_comm (γ 1) (c : X)]
      linarith
  have dyz : 0 < dist (Metric.toGlueL hΦ hΦ (γ 1)) (Metric.toGlueR hΦ hΦ (γ 1)) := by
    rw [hLR, add_zero]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl (γ 1) h1
    refine lt_of_lt_of_le hε (le_ciInf fun c => ?_)
    have hc : ε ≤ dist (γ 1) (c : X) := by
      by_contra hlt
      push_neg at hlt
      have hmem : (c : X) ∈ Metric.ball (γ 1) ε := by
        rw [Metric.mem_ball, dist_comm]
        exact hlt
      exact hball hmem c.2
    linarith
  have ha : 0 < t * L := mul_pos htpos hLpos
  have hb : 0 < (1 - t) * L := mul_pos (by linarith) hLpos
  have key := hcomp (Metric.toGlueL hΦ hΦ (γ t)) (Metric.toGlueL hΦ hΦ (γ 0))
    (Metric.toGlueL hΦ hΦ (γ 1)) (Metric.toGlueR hΦ hΦ (γ 1))
    (by rw [dpx]; exact ha) (by rw [dpy]; exact hb) (by rw [dpz]; exact hb)
  rw [dpx, dpy, dpz, dxy, dzx] at key
  rw [OMA_aux_angle_pi k _ _ hk0 ha hb, OMA_aux_angle_pi k _ _ hk0 hb ha] at key
  have hpos := OMA_aux_angle_pos k _ _ hk0 hb dyz
  linarith [Real.pi_pos]
