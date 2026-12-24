import OMAStatements.S_mo_365457

open OMA.S_mo_365457 Metric Real

namespace DoubleProof

lemma straight {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    comparisonAngle k a b (a + b) = π := by
  have h := mul_pos (sinh_pos_iff.mpr (mul_pos hk ha)) (sinh_pos_iff.mpr (mul_pos hk hb))
  unfold comparisonAngle
  rw [mul_add, Real.cosh_add, sub_add_cancel_left, neg_div, div_self h.ne', arccos_neg_one]

lemma acutePos {k a c : ℝ} (hk : 0 < k) (ha : 0 < a) (hc : 0 < c) :
    0 < comparisonAngle k a a c := by
  have h := sinh_pos_iff.mpr (mul_pos hk ha)
  unfold comparisonAngle
  rw [arccos_pos, div_lt_iff₀ (mul_pos h h), one_mul, ← sq, ← sq, Real.cosh_sq]
  linarith [Real.one_lt_cosh.mpr (mul_pos hk hc).ne']

end DoubleProof

open DoubleProof

theorem OMA.solution : type_of% @OMA.S_mo_365457.main := by
  intro X _ B _ hB hcomp γ hγ h₀ h₁ t ht hp
  obtain ⟨k, hk, H⟩ := hcomp
  let i : Isometry (Subtype.val : B → X) := Isometry.of_dist_eq fun _ _ => rfl
  let L : X → Double B := toGlueL i i
  let R : X → Double B := toGlueR i i
  have cross (x y : X) : dist (L x) (R y) =
      (⨅ b : B, dist x b.val + dist y b.val) + 0 := by rfl
  have e : L (γ t) = R (γ t) := congrFun (toGlue_commute i i) ⟨γ t, hp⟩
  have dl : ∀ x y, dist (L x) (L y) = dist x y := (toGlueL_isometry i i).dist_eq
  have dr : ∀ x y, dist (R x) (R y) = dist x y := (toGlueR_isometry i i).dist_eq
  have ha : 0 < dist (γ t) (γ 0) := dist_pos.mpr (fun h => h₀ (h ▸ hp))
  have hb : 0 < dist (γ t) (γ 1) := dist_pos.mpr (fun h => h₁ (h ▸ hp))
  have path : dist (γ 0) (γ 1) = dist (γ t) (γ 0) + dist (γ t) (γ 1) := by
    rw [hγ t ht 0 ⟨le_rfl, zero_le_one⟩, hγ t ht 1 ⟨zero_le_one, le_rfl⟩,
      sub_zero, abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring
  have far : dist (L (γ 1)) (R (γ 0)) = dist (γ t) (γ 1) + dist (γ t) (γ 0) := by
    apply le_antisymm
    · have h := dist_triangle (L (γ 1)) (L (γ t)) (R (γ 0))
      rwa [dl, e, dr, dist_comm (γ 1)] at h
    · rw [cross, add_zero, add_comm, ← path]
      apply le_ciInf
      intro b
      rw [add_comm, dist_comm (γ 1)]
      exact dist_triangle _ _ _
  have sep : 0 < dist (R (γ 0)) (L (γ 0)) := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl (γ 0) (show γ 0 ∈ Bᶜ from h₀)
    rw [dist_comm, cross, add_zero]
    apply lt_of_lt_of_le hr
    apply le_ciInf
    intro b
    have hh : r ≤ dist (γ 0) b.val := by
      by_contra! h
      rw [dist_comm] at h
      exact hball (Metric.mem_ball.mpr h) b.property
    exact le_add_of_le_of_nonneg hh dist_nonneg
  have px : dist (L (γ t)) (R (γ 0)) = dist (γ t) (γ 0) := by rw [e, dr]
  have h := H (L (γ t)) (L (γ 0)) (L (γ 1)) (R (γ 0))
    (by rwa [dl]) (by rwa [dl]) (by rwa [px])
  rw [dl, dl, dl, px, far, path, straight hk ha hb, straight hk hb ha] at h
  linarith [acutePos hk ha sep]
