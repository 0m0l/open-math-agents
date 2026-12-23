import OMAReductions.R_mo_295287_R1

-- Credit: @bigdegenenergy

open Filter Set
open scoped Topology InnerProductSpace
open OMA.S_mo_295287 (E)

namespace Mo295287H1

private abbrev disk (n : ℕ) := Metric.closedBall (0 : E n) 1
private abbrev boundary (n : ℕ) := Metric.sphere (0 : E n) 1

/-- A continuous strict inequality on the sphere holds on a whole outer shell. -/
private theorem shell {n : ℕ} {h : E n → ℝ} (hh : ContinuousOn h (disk n))
    (hs : ∀ p ∈ boundary n, 0 < h p) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ p ∈ disk n, a < ‖p‖ → 0 < h p := by
  let K := disk n ∩ h ⁻¹' Iic 0
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : E n) 1).of_isClosed_subset
      (hh.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic) inter_subset_left
  by_cases he : K.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn he continuous_norm.continuousOn
    have hzle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
    have hzlt : ‖z‖ < 1 := hzle.lt_of_ne (fun eq =>
      (not_lt_of_ge hz.2) (hs z (mem_sphere_zero_iff_norm.mpr eq)))
    refine ⟨‖z‖, norm_nonneg _, hzlt, ?_⟩
    intro p hp hzp
    exact lt_of_not_ge (fun hbad => (not_le_of_gt hzp) (hmax (show p ∈ K from ⟨hp, hbad⟩)))
  · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro p hp _
    exact lt_of_not_ge (fun hbad => he ⟨p, hp, hbad⟩)

private theorem contraction {n : ℕ} {F : E n → E n}
    (hne : (boundary n).Nonempty) (hS : MapsTo F (boundary n) (boundary n))
    (hF : ContDiffOn ℝ 1 F (disk n))
    (hbound : ∀ p ∈ boundary n, |⟪F p, fderivWithin ℝ F (disk n) p p⟫_ℝ| < 1) :
    ∃ q a : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ a ∧ a < 1 ∧
      ∀ x ∈ disk n, a < ‖x‖ → 1 - ‖F x‖ ^ 2 ≤ q * (1 - ‖x‖ ^ 2) := by
  let L := fderivWithin ℝ F (disk n)
  let A := fun p => ⟪F p, L p p⟫_ℝ
  have hUD : UniqueDiffOn ℝ (disk n) := by
    apply uniqueDiffOn_convex (convex_closedBall (0 : E n) 1)
    exact ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩
  have hL : ContinuousOn L (disk n) := hF.continuousOn_fderivWithin hUD le_rfl
  have hA : ContinuousOn A (disk n) := hF.continuousOn.inner (hL.clm_apply continuousOn_id)
  have hSD : boundary n ⊆ disk n := Metric.sphere_subset_closedBall
  obtain ⟨p₀, hp₀, hm⟩ := (isCompact_sphere (0 : E n) 1).exists_isMaxOn hne
    (continuous_abs.comp_continuousOn (hA.mono hSD))
  let q := (1 + |A p₀|) / 2
  have hpmax : |A p₀| < 1 := hbound p₀ hp₀
  have hq₀ : 0 < q := by dsimp [q]; linarith [abs_nonneg (A p₀)]
  have hq₁ : q < 1 := by dsimp [q]; linarith
  obtain ⟨a, ha₀, ha₁, ha⟩ := shell
    (h := fun z => q * ‖z‖ ^ 2 - A z)
    (((continuous_norm.continuousOn.pow 2).const_mul q).sub hA) (by
      intro p hp
      rw [mem_sphere_zero_iff_norm.mp hp, one_pow, mul_one]
      have hm' : |A p| ≤ |A p₀| := hm hp
      dsimp [q]
      linarith [le_abs_self (A p)])
  refine ⟨q, a, hq₀, hq₁, ha₀, ha₁, ?_⟩
  intro x hx hax
  let r := ‖x‖
  have hr₀ : 0 < r := ha₀.trans_lt hax
  have hr₁ : r ≤ 1 := mem_closedBall_zero_iff.mp hx
  rcases hr₁.eq_or_lt with hr | hr
  · have hxS := mem_sphere_zero_iff_norm.mpr hr
    rw [mem_sphere_zero_iff_norm.mp (hS hxS), show ‖x‖ = 1 from hr]
    simp
  let p := r⁻¹ • x
  have hp : ‖p‖ = 1 := by
    dsimp [p]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
    exact inv_mul_cancel₀ hr₀.ne'
  have hpx : r • p = x := by
    dsimp [p]
    rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
  have hnrm (t : ℝ) (ht : 0 ≤ t) : ‖t • p‖ = t := by
    rw [norm_smul, hp, mul_one, Real.norm_of_nonneg ht]
  have hmap : MapsTo (fun t : ℝ => t • p) (Icc r 1) (disk n) := by
    intro t ht
    exact mem_closedBall_zero_iff.mpr ((hnrm t (hr₀.le.trans ht.1)).trans_le ht.2)
  let G := fun t : ℝ => ‖F (t • p)‖ ^ 2 - q * t ^ 2
  let G' := fun t : ℝ => 2 * ⟪F (t • p), L (t • p) p⟫_ℝ - q * (2 * t)
  have hG : ContinuousOn G (Icc r 1) := by
    have hline : Continuous fun t : ℝ => t • p := continuous_id.smul continuous_const
    exact ((((hF.continuousOn.comp hline.continuousOn hmap).norm).pow 2).sub
      ((continuous_id.pow 2).const_mul q).continuousOn)
  have hG' : ∀ t ∈ Ioo r 1, HasDerivAt G (G' t) t := by
    intro t ht
    have htD := hmap (Ioo_subset_Icc_self ht)
    have hd := ((hF.differentiableOn (by simp)) _ htD).hasFDerivWithinAt.norm_sq
    have hline : HasDerivAt (fun s : ℝ => s • p) p t := by
      simpa using (hasDerivAt_id' (x := t)).smul_const p
    have htnear : ∀ᶠ s : ℝ in 𝓝 t, s ∈ Ioo r 1 := isOpen_Ioo.mem_nhds ht
    have hnear : ∀ᶠ s : ℝ in 𝓝 t, s • p ∈ disk n :=
      htnear.mono (fun s hs => hmap (Ioo_subset_Icc_self hs))
    have hder : HasDerivAt (fun s : ℝ => ‖F (s • p)‖ ^ 2)
        (2 * ⟪F (t • p), L (t • p) p⟫_ℝ) t := by
      simpa [L, Function.comp_def, innerSL_apply_apply] using hd.comp_hasDerivAt t hline hnear
    have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact hder.sub (hpow.const_mul q)
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope G G' hr hG hG'
  have ht₀ : 0 < t := hr₀.trans ht.1
  have hA' := ha (t • p) (hmap (Ioo_subset_Icc_self ht)) (by
    rw [hnrm t ht₀.le]
    exact hax.trans ht.1)
  have hmul : t * ⟪F (t • p), L (t • p) p⟫_ℝ < t * (q * t) := by
    change 0 < q * ‖t • p‖ ^ 2 - A (t • p) at hA'
    rw [hnrm t ht₀.le] at hA'
    dsimp only [A] at hA'
    rw [map_smul, real_inner_smul_right] at hA'
    linarith only [show t * (q * t) = q * t ^ 2 by ring, hA']
  have hle : G' t ≤ 0 := by
    have := lt_of_mul_lt_mul_left hmul ht₀.le
    dsimp [G']
    linarith
  have hdiff : G 1 - G r ≤ 0 := by
    rw [heq] at hle
    exact le_of_not_gt (fun hpos => (not_lt_of_ge hle) (div_pos hpos (sub_pos.mpr hr)))
  have hpF : ‖F p‖ = 1 := mem_sphere_zero_iff_norm.mp (hS (mem_sphere_zero_iff_norm.mpr hp))
  simp only [G, one_smul, hpx, hpF, one_pow, mul_one] at hdiff
  change 1 - ‖F x‖ ^ 2 ≤ q * (1 - r ^ 2)
  linarith

end Mo295287H1

open Mo295287H1

theorem OMA.solution : OMA.R_mo_295287_R1.H1 := by
  intro n hn f D S hfD hf hfS hex
  obtain ⟨m, hm, hbound⟩ := hex
  let F := f^[m]
  have hFm : MapsTo F (disk n) (disk n) := hfD.iterate m
  have hFs : MapsTo F (boundary n) (boundary n) := hfS.iterate m
  have hfDiff : ∀ j : ℕ, ContDiffOn ℝ 1 (f^[j]) (disk n) := by
    intro j
    induction j with
    | zero => simpa only [Function.iterate_zero] using
        (contDiffOn_id : ContDiffOn ℝ 1 (id : E n → E n) (disk n))
    | succ j ih =>
      rw [Function.iterate_succ']
      exact hf.comp ih (hfD.iterate j)
  let p : E n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1
  have hp : ‖p‖ = 1 := by simp [p]
  obtain ⟨q, a, hq₀, hq₁, ha₀, ha₁, hcon⟩ := contraction
    ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩ hFs (hfDiff m) hbound
  let x := ((a + 1) / 2) • p
  have hxn : ‖x‖ = (a + 1) / 2 := by
    dsimp [x]
    rw [norm_smul, hp, mul_one, Real.norm_of_nonneg (by linarith)]
  have hxa : a < ‖x‖ := by rw [hxn]; linarith
  have hx1 : ‖x‖ < 1 := by rw [hxn]; linarith
  refine ⟨x, mem_ball_zero_iff.mpr hx1, ?_⟩
  let u := fun j : ℕ => F^[j] x
  have huD (j : ℕ) : u j ∈ disk n := hFm.iterate j (mem_closedBall_zero_iff.mpr hx1.le)
  have hu1 (j : ℕ) : ‖u j‖ ≤ 1 := mem_closedBall_zero_iff.mp (huD j)
  have hu (j : ℕ) : a < ‖u j‖ ∧ 1 - ‖u j‖ ^ 2 ≤ q ^ j * (1 - ‖x‖ ^ 2) := by
    induction j with
    | zero => simpa [u] using hxa
    | succ j ih =>
      have hc := hcon (u j) (huD j) ih.1
      have he : u (j + 1) = F (u j) := Function.iterate_succ_apply' F j x
      rw [he]
      have hd : 0 ≤ 1 - ‖u j‖ ^ 2 := by nlinarith [norm_nonneg (u j), hu1 j]
      constructor
      · have hh : q * (1 - ‖u j‖ ^ 2) ≤ 1 - ‖u j‖ ^ 2 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hq₁.le hd
        have hs : ‖u j‖ ^ 2 ≤ ‖F (u j)‖ ^ 2 := by linarith
        exact ih.1.trans_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs)
      · calc
          _ ≤ q * (1 - ‖u j‖ ^ 2) := hc
          _ ≤ q * (q ^ j * (1 - ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left ih.2 hq₀.le
          _ = _ := by rw [pow_succ]; ring
  have hlim : Tendsto (fun j => ‖u j‖) atTop (𝓝 1) := by
    have hl : Tendsto (fun j : ℕ => 1 - q ^ j * (1 - ‖x‖ ^ 2)) atTop (𝓝 1) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).mul_const
        (1 - ‖x‖ ^ 2)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun j => ?_) hu1
    have hs : ‖u j‖ ^ 2 ≤ ‖u j‖ := by nlinarith [norm_nonneg (u j), hu1 j]
    linarith [(hu j).2]
  -- Continuity and sphere invariance control each of the finitely many phases.
  apply tendsto_order.mpr
  refine ⟨?_, fun b hb => Eventually.of_forall (fun k => ?_)⟩
  · intro b hb
    have hphases : ∀ᶠ j in atTop, ∀ i : Fin m, b < ‖f^[i.val] (u j)‖ := by
      apply eventually_all.mpr
      intro i
      obtain ⟨c, _, hc, hci⟩ := shell
        (h := fun z => ‖f^[i.val] z‖ - b)
        (((hfDiff i.val).continuousOn.norm).sub continuousOn_const) (by
          intro z hz
          rw [mem_sphere_zero_iff_norm.mp (hfS.iterate i.val hz)]
          exact sub_pos.mpr hb)
      filter_upwards [hlim.eventually_const_lt hc] with j hj
      exact sub_pos.mp (hci (u j) (huD j) hj)
    have hdiv := (Nat.tendsto_div_const_atTop (Nat.ne_of_gt hm)).eventually hphases
    filter_upwards [hdiv] with k hk
    have hrew : f^[k] x = f^[k % m] (u (k / m)) := by
      conv_lhs => rw [← Nat.mod_add_div k m]
      rw [Function.iterate_add_apply, Function.iterate_mul]
    rw [hrew]
    exact hk ⟨k % m, Nat.mod_lt k hm⟩
  · exact (mem_closedBall_zero_iff.mp (hfD.iterate k (mem_closedBall_zero_iff.mpr hx1.le))).trans_lt hb
