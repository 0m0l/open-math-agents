import OMAStatements.S_mo_438057

section

open Set OMA.S_mo_438057

private theorem profile_monotone {c : ℝ} (hc : 0 < c) :
    MonotoneOn (profile c) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hx' : 0 < c + 2 * x := by linarith
  have hy' : 0 < c + 2 * y := by linarith
  have hdiff : profile c y - profile c x =
      c * (y - x) * (c * (x + y) + 2 * x * y) /
        (2 * (c + 2 * x) * (c + 2 * y)) := by
    unfold profile
    field_simp [ne_of_gt hx', ne_of_gt hy'] <;> ring
  have hnonneg : 0 ≤ profile c y - profile c x := by
    rw [hdiff]
    exact div_nonneg
      (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hxy))
        (add_nonneg (mul_nonneg hc.le (add_nonneg hx hy))
          (mul_nonneg (mul_nonneg (by norm_num) hx) hy)))
      (by positivity)
  linarith

private theorem profile_convex {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ici 0) (profile c) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change profile c (a * x + b * y) ≤ a * profile c x + b * profile c y
  have hx' : 0 < c + 2 * x := by linarith
  have hy' : 0 < c + 2 * y := by linarith
  have hz' : 0 < c + 2 * (a * x + b * y) := by positivity
  have hdiff : a * profile c x + b * profile c y - profile c (a * x + b * y) =
      c ^ 3 * a * b * (x - y) ^ 2 /
        (2 * (c + 2 * x) * (c + 2 * y) * (c + 2 * (a * x + b * y))) := by
    unfold profile
    field_simp [ne_of_gt hx', ne_of_gt hy', ne_of_gt hz'] <;>
      rw [show b = 1 - a by linarith] <;> ring
  have hnonneg : 0 ≤ a * profile c x + b * profile c y - profile c (a * x + b * y) := by
    rw [hdiff]
    positivity
  linarith

private theorem profile_le_rescaled_cubic {c r s : ℝ} (hc : 0 < c)
    (hr : 0 ≤ r) (hs : c * s ^ 3 ≤ r ^ 3) :
    let t := c / (c + r)
    t * profile c r ≤ (t * r) ^ 2 / 2 - (t * s) ^ 3 / 6 := by
  dsimp only
  let t : ℝ := c / (c + r)
  change t * profile c r ≤ (t * r) ^ 2 / 2 - (t * s) ^ 3 / 6
  have dpos : 0 < c + r := by linarith
  have epos : 0 < c + 2 * r := by linarith
  have ht : 0 ≤ t := div_nonneg hc.le dpos.le
  have hs' : s ^ 3 ≤ r ^ 3 / c := (le_div_iff₀ hc).2 (by simpa [mul_comm] using hs)
  have hbound : (t * s) ^ 3 / 6 ≤ t ^ 3 * (r ^ 3 / c) / 6 := by
    rw [mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (pow_nonneg ht _))
      (by norm_num)
  have hdiff : (t * r) ^ 2 / 2 - t ^ 3 * (r ^ 3 / c) / 6 - t * profile c r =
      c ^ 2 * r ^ 3 * (2 * c + r) / (6 * (c + r) ^ 3 * (c + 2 * r)) := by
    dsimp [t, profile]
    field_simp [ne_of_gt hc, ne_of_gt dpos, ne_of_gt epos] <;> ring
  have hnonneg : 0 ≤ (t * r) ^ 2 / 2 - t ^ 3 * (r ^ 3 / c) / 6 - t * profile c r := by
    rw [hdiff]
    positivity
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA hVzero hVconv hVlower
  refine ⟨?_, ?_⟩
  · let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ‖A y‖
    have hg : ConvexOn ℝ Set.univ g := by
      simpa [g, Function.comp_def] using
        (convexOn_norm (E := EuclideanSpace ℝ (Fin n))
          (s := Set.univ) convex_univ).comp_linearMap A
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have hg₀ (z) : 0 ≤ g z := norm_nonneg _
    have hcomb : 0 ≤ a * g x + b * g y :=
      add_nonneg (mul_nonneg ha (hg₀ x)) (mul_nonneg hb (hg₀ y))
    have hle : g (a • x + b • y) ≤ a * g x + b * g y :=
      hg.2 hx hy ha hb hab
    exact (profile_monotone hc (hg₀ _) hcomb hle).trans
      ((profile_convex hc).2 (hg₀ x) (hg₀ y) ha hb hab)
  · intro y
    let r : ℝ := ‖A y‖
    let t : ℝ := c / (c + r)
    have hr : 0 ≤ r := norm_nonneg _
    have hd : 0 < c + r := by linarith
    have ht : 0 < t := div_pos hc hd
    have ht1 : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    have hVscale : V (t • y) ≤ t * V y := by
      have hJ := hVconv.2 (Set.mem_univ y) (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n)))
        ht.le (sub_nonneg.mpr ht1) (show t + (1 - t) = 1 by ring)
      simpa [hVzero, smul_eq_mul] using hJ
    have hTaylor : (t * r) ^ 2 / 2 - (t * ‖y‖) ^ 3 / 6 ≤ V (t • y) := by
      simpa [r, norm_smul, Real.norm_eq_abs, abs_of_pos ht] using hVlower (t • y)
    have hprofile := profile_le_rescaled_cubic hc hr (hA y)
    change t * profile c r ≤ (t * r) ^ 2 / 2 - (t * ‖y‖) ^ 3 / 6 at hprofile
    exact le_of_mul_le_mul_left (hprofile.trans (hTaylor.trans hVscale)) ht

end
