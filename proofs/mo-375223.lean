import OMAStatements.S_mo_375223

open OMA.S_mo_375223

namespace OMA.P_mo_375223

noncomputable def F (x : ℝ) : ℝ := if x < 3 / 2 then 0 else 1

theorem F_lip : LipschitzOnWith 1 F (Set.Ioo 0 1 ∪ Set.Ioo 2 3) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [Set.mem_union, Set.mem_Ioo] at hx hy
  simp only [F, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [if_pos (by linarith), if_pos (by linarith)]; simp
  · rw [if_pos (by linarith), if_neg (by linarith)]
    rw [abs_of_neg (by linarith : x - y < 0)]; norm_num; linarith
  · rw [if_neg (by linarith), if_pos (by linarith)]
    rw [abs_of_pos (by linarith : x - y > 0)]; norm_num; linarith
  · rw [if_neg (by linarith), if_neg (by linarith)]; simp

theorem F_deriv (x : ℝ) (hx : x ∈ Set.Ioo 0 1 ∪ Set.Ioo 2 3) : deriv F x = 0 := by
  simp only [Set.mem_union, Set.mem_Ioo] at hx
  rcases hx with hx | hx
  · have h : F =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show x < 3 / 2 by linarith)] with y hy
      simp only [F, Set.mem_Iio] at hy ⊢
      rw [if_pos hy]
    rw [h.deriv_eq]; simp
  · have h : F =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show 3 / 2 < x by linarith)] with y hy
      simp only [F, Set.mem_Ioi] at hy ⊢
      rw [if_neg (by linarith)]
    rw [h.deriv_eq]; simp

end OMA.P_mo_375223

open OMA.P_mo_375223 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375223.main) := by
  intro h
  obtain ⟨g, K, hg, heq, hae⟩ := h (Set.Ioo 0 1 ∪ Set.Ioo 2 3) F 1 0
    (isOpen_Ioo.union isOpen_Ioo) F_lip le_rfl
    (by
      apply MeasureTheory.ae_restrict_of_forall_mem (measurableSet_Ioo.union measurableSet_Ioo)
      intro x hx
      rw [F_deriv x hx]; simp)
  have h0 : ∀ᵐ x, x ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2) → HasDerivAt g 0 x := by
    filter_upwards [hg.ae_differentiableAt, hae] with x hd hx _
    have : deriv g x = 0 := abs_nonpos_iff.mp hx
    rw [← this]; exact hd.hasDerivAt
  obtain ⟨c, hc⟩ :=
    (hg.lipschitzOnWith (s := Set.uIcc (1 / 2 : ℝ) (5 / 2))).absolutelyContinuousOnInterval
      |>.const_of_ae_hasDerivAt_zero h0
  have h1 := hc (1 / 2) Set.left_mem_uIcc
  have h2 := hc (5 / 2) Set.right_mem_uIcc
  have e1 : g (1 / 2) = 0 := by
    rw [heq (by left; constructor <;> norm_num)]; simp [F]; norm_num
  have e2 : g (5 / 2) = 1 := by
    rw [heq (by right; constructor <;> norm_num)]; simp [F]; norm_num
  linarith
