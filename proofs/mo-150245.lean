import OMAStatements.S_mo_150245

namespace HomogeneousOrbits

open OMA.S_mo_150245 Set
open scoped Topology

private theorem scale_curve {F : Phase → Phase} (hF : Homogeneous F)
    {γ : ℝ → Phase} (hγ : IntegralCurve F γ) (r : ℝ) (hr : 0 < r) :
    IntegralCurve F (fun t ↦ r • γ t) := by
  intro t
  rw [hF r hr]
  exact (hγ t).const_smul r

/-- A periodic trajectory is approximated uniformly by periodic trajectories
with different images. Thus it cannot be an isolated periodic orbit. -/
theorem nearby_periodic_orbits {F : Phase → Phase} (hF : Homogeneous F)
    {γ : ℝ → Phase} (hγ : IntegralCurve F γ) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic γ T) (hn : ∃ t, γ t ≠ 0) :
    ∀ ε > (0 : ℝ), ∃ η : ℝ → Phase, IntegralCurve F η ∧ Function.Periodic η T ∧
      range η ≠ range γ ∧ ∀ t, ‖η t - γ t‖ < ε := by
  intro ε hε
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hk : IsCompact (range γ) := by
    rw [← hp.image_Icc hT 0]
    exact isCompact_Icc.image hc
  obtain ⟨z,⟨t, rfl⟩,hz⟩ := hk.exists_isMaxOn (range_nonempty γ) continuous_norm.continuousOn
  have hmax (s : ℝ) : ‖γ s‖ ≤ ‖γ t‖ := hz (mem_range_self s)
  obtain ⟨u,hu⟩ := hn
  have hpos : 0 < ‖γ t‖ := (norm_pos_iff.mpr hu).trans_le (hmax u)
  let a := ε / (2 * ‖γ t‖)
  have ha : 0 < a := div_pos hε (by positivity)
  have he : a * ‖γ t‖ = ε / 2 := by
    dsimp [a]
    field_simp
  have hr : 0 < 1 + a := by linarith
  refine ⟨fun s ↦ (1+a) • γ s, scale_curve hF hγ _ hr, fun s ↦ ?_, ?_, ?_⟩
  · exact congrArg (fun z : Phase ↦ (1+a) • z) (hp s)
  · intro eq
    have hh : (1+a) • γ t ∈ range γ := eq ▸ mem_range_self (f := fun s ↦ (1+a) • γ s) t
    obtain ⟨v,hv⟩ := hh
    have h := hmax v
    rw [hv, norm_smul, Real.norm_of_nonneg hr.le] at h
    nlinarith
  · intro s
    simp only [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (hmax s) ha.le).trans_lt (by linarith)

theorem eq_linearization {F : Phase → Phase} (hF : Homogeneous F)
    (hd : DifferentiableAt ℝ F 0) (x : Phase) : F x = fderiv ℝ F 0 x := by
  have hzero : F 0 = 0 := by
    have h := hF 2 (by norm_num) 0
    simp only [smul_zero, two_smul] at h
    exact add_left_cancel (show F 0 + F 0 = F 0 + 0 by simpa using h.symm)
  have hl : HasDerivAt (fun s : ℝ ↦ s • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have hd0 : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • x) := by simpa using hd.hasFDerivAt
  have h := hd0.comp_hasDerivAt (0 : ℝ) hl
  have hr : HasDerivWithinAt (fun s : ℝ ↦ F (s • x)) (fderiv ℝ F 0 x) (Ici 0) 0 := by
    simpa [Function.comp_def] using h.hasDerivWithinAt (s := Ici 0)
  have hlin : HasDerivAt (fun s : ℝ ↦ s • F x) (F x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (F x)
  have hEq : EqOn (fun s : ℝ ↦ F (s • x)) (fun s : ℝ ↦ s • F x) (Ici 0) := by
    intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with h0 | hpos
    · simp [← h0,hzero]
    · exact hF s hpos x
  have hp : HasDerivWithinAt (fun s : ℝ ↦ F (s • x)) (F x) (Ici (0:ℝ)) 0 :=
    hlin.hasDerivWithinAt.congr hEq (by simp [hzero])
  exact (hp.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans (hr.derivWithin (uniqueDiffWithinAt_Ici _))

private theorem split_chart {F : Phase → Phase} (hom : Homogeneous F) {γ : ℝ → Phase}
    (trajectory : IntegralCurve F γ) (l : Phase →L[ℝ] ℝ) (t : ℝ) (pos : 0 < l (γ t)) :
    let u := fun s : ℝ ↦ (l (γ s))⁻¹ • γ s
    l (u t) = 1 ∧ HasDerivAt u (F (u t) - l (F (u t)) • u t) t ∧
    HasDerivAt (fun s ↦ l (γ s)) (l (γ t) * l (F (u t))) t := by
  dsimp only
  let r := l (γ t)
  have hr : r ≠ 0 := pos.ne'
  have radius := l.hasFDerivAt.comp_hasDerivAt t (trajectory t)
  change HasDerivAt (fun s ↦ l (γ s)) (l (F (γ t))) t at radius
  rw [hom _ (inv_pos.mpr pos),map_smul]
  change r⁻¹ * r = 1 ∧ _ ∧ _
  refine ⟨inv_mul_cancel₀ hr, ?_, ?_⟩
  · have h := (radius.inv pos.ne').smul (trajectory t)
    apply h.congr_deriv
    funext j
    simp [Pi.smul_apply, smul_eq_mul, map_smul]
    <;> field_simp [pos.ne']
    <;> ring
  · apply radius.congr_deriv
    rw [map_smul]
    change l (F (γ t)) = r * (r⁻¹ * l (F (γ t)))
    rw [← mul_assoc,mul_inv_cancel₀ hr,one_mul]

end HomogeneousOrbits

theorem OMA.solution : type_of% @OMA.S_mo_150245.main := by
  intro F v e A μ ν d₀ hom _ _ _ _ _ _ _ _ _ d
  exact ⟨fun _ hγ l t ht ↦ HomogeneousOrbits.split_chart (hom d) hγ l t ht,
    fun _ hγ _ hT hp hn ↦ HomogeneousOrbits.nearby_periodic_orbits (hom d) hγ hT hp hn,
    fun hd x ↦ HomogeneousOrbits.eq_linearization (hom d) hd x⟩
