import OMAReductions.R_mo_510865_R1

/-! Credit: @bigdegenenergy. The Alexander contraction on the unit disk. -/

open OMA.S_mo_510865 Set Filter Topology

namespace AlexanderDisk

noncomputable section

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev D (m : ℕ) := ↥(Metric.closedBall (0 : E m) 1)
private abbrev G (m : ℕ) := BoundaryFixingHomeomorphs (D m) {x | ‖x.val‖ = 1}
private abbrev I := ↥unitInterval

variable {m : ℕ}

private theorem diskNorm (x : D m) : ‖x.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using x.property

-- This radial cutoff extends the input of the rescaled map outside the small disk.
private def radial (t : I) (x : E m) : D m :=
  ⟨(max (t : ℝ) ‖x‖)⁻¹ • x, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ((norm_nonneg x).trans (le_max_right _ _)))]
    by_cases h : max (t : ℝ) ‖x‖ = 0
    · simp [h]
    · exact (inv_mul_le_one₀ (lt_of_le_of_ne ((norm_nonneg x).trans (le_max_right _ _))
        (Ne.symm h))).mpr (le_max_right _ _)⟩

private def core (t : I) (g : G m) (x : E m) : E m :=
  (t : ℝ) • (g.val (radial t x)).val

private theorem coreBound (t : I) (g : G m) (x : E m) : ‖core t g x‖ ≤ (t : ℝ) := by
  rw [core, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  simpa using mul_le_mul_of_nonneg_left (diskNorm (g.val (radial t x))) t.property.1

private theorem radialVal (t : I) (x : E m) (hx : ‖x‖ ≤ (t : ℝ)) :
    (radial t x).val = (t : ℝ)⁻¹ • x := by
  change (max (t : ℝ) ‖x‖)⁻¹ • x = _
  rw [max_eq_left hx]

private theorem coreBoundary (t : I) (g : G m) (x : E m) (hx : ‖x‖ = (t : ℝ)) :
    core t g x = x := by
  by_cases ht : (t : ℝ) = 0
  · have hzero : x = 0 := norm_eq_zero.mp (hx.trans ht)
    simp [core, ht, hzero]
  · have hfix : ‖(radial t x).val‖ = 1 := by
      rw [radialVal t x hx.le, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr t.property.1), hx, inv_mul_cancel₀ ht]
    rw [core, g.property (radial t x) hfix, radialVal t x hx.le,
      smul_smul, mul_inv_cancel₀ ht, one_smul]

private theorem continuousCore : Continuous (fun p : I × (G m × E m) => core p.1 p.2.1 p.2.2) := by
  let r (p : I × (G m × E m)) : ℝ := (p.1 : ℝ)
  have hr : Continuous r := continuous_subtype_val.comp continuous_fst
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  by_cases hp : r p = 0
  · have hzero : core p.1 p.2.1 p.2.2 = 0 := by simp [core, show (p.1 : ℝ) = 0 from hp]
    change Tendsto (fun q : I × (G m × E m) => core q.1 q.2.1 q.2.2) (𝓝 p)
      (𝓝 (core p.1 p.2.1 p.2.2))
    rw [hzero, Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ q in 𝓝 p, r q < ε :=
      hr.continuousAt (gt_mem_nhds (hp.symm ▸ hε))
    filter_upwards [hsmall] with q hq
    rw [dist_zero_right]
    exact (coreBound q.1 q.2.1 q.2.2).trans_lt hq
  · have hx : Continuous (fun q : I × (G m × E m) => q.2.2) :=
      continuous_snd.comp continuous_snd
    have hmax : Continuous (fun q => max (r q) ‖q.2.2‖) := hr.max hx.norm
    have hne : max (r p) ‖p.2.2‖ ≠ 0 :=
      ne_of_gt ((lt_of_le_of_ne p.1.property.1 (Ne.symm hp)).trans_le (le_max_left _ _))
    have hrad : ContinuousAt (fun q : I × (G m × E m) => radial q.1 q.2.2) p := by
      apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      exact (hmax.continuousAt.inv₀ hne).smul hx.continuousAt
    let j (g : G m) : C(D m, D m) := ⟨g.val, g.val.continuous⟩
    have hj : Continuous j := continuous_induced_dom
    have hmap : Continuous (fun q : I × (G m × E m) => j q.2.1) :=
      hj.comp (continuous_fst.comp continuous_snd)
    exact hr.continuousAt.smul (continuousAt_subtype_val.comp (hmap.continuousAt.eval hrad))

private def ambient (t : I) (g : G m) (x : E m) : E m :=
  if ‖x‖ ≤ (t : ℝ) then core t g x else x

private theorem continuousAmbient :
    Continuous (fun p : I × (G m × E m) => ambient p.1 p.2.1 p.2.2) := by
  have hx : Continuous (fun p : I × (G m × E m) => p.2.2) :=
    continuous_snd.comp continuous_snd
  have ht : Continuous (fun p : I × (G m × E m) => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  unfold ambient
  refine Continuous.if (fun p hp => coreBoundary p.1 p.2.1 p.2.2 ?_) continuousCore hx
  exact frontier_le_subset_eq hx.norm ht hp

private def disk (t : I) (g : G m) (x : D m) : D m :=
  ⟨ambient t g x.val, by
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold ambient
    split
    · exact (coreBound t g x.val).trans t.property.2
    · exact diskNorm x⟩

set_option maxHeartbeats 1000000 in
private theorem continuousDisk :
    Continuous (fun p : (I × G m) × D m => disk p.1.1 p.1.2 p.2) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  let k (p : (I × G m) × D m) : I × (G m × E m) := (p.1.1, p.1.2, p.2.val)
  have hk : Continuous k := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have h := (continuousAmbient (m := m)).comp hk
  exact h

private theorem diskZero (t : I) (g : G m) (x : D m) (ht : (t : ℝ) = 0) : disk t g x = x := by
  apply Subtype.ext
  change ambient t g x.val = x.val
  unfold ambient
  split
  · rename_i hx
    have hzero : x.val = 0 := norm_eq_zero.mp (le_antisymm (ht ▸ hx) (norm_nonneg _))
    simp [core, ht, hzero]
  · rfl

private theorem diskOutside (t : I) (g : G m) (x : D m) (hx : ¬ ‖x.val‖ ≤ (t : ℝ)) :
    disk t g x = x := by
  apply Subtype.ext
  exact if_neg hx

private theorem diskFix (t : I) (g : G m) (x : D m) (hx : ‖x.val‖ = 1) : disk t g x = x := by
  by_cases h : ‖x.val‖ ≤ (t : ℝ)
  · have he : ‖x.val‖ = (t : ℝ) := le_antisymm h (hx.symm ▸ t.property.2)
    apply Subtype.ext
    change ambient t g x.val = x.val
    rw [ambient, if_pos h, coreBoundary t g x.val he]
  · exact diskOutside t g x h

private def invert (g : G m) : G m :=
  ⟨g.val.symm, fun x hx => calc
    g.val.symm x = g.val.symm (g.val x) := congrArg g.val.symm (g.property x hx).symm
    _ = x := g.val.symm_apply_apply x⟩

private theorem diskInside (t : I) (g : G m) (x : D m) (hx : ‖x.val‖ ≤ (t : ℝ)) :
    (disk t g x).val = (t : ℝ) • (g.val (radial t x.val)).val := by
  change ambient t g x.val = _
  rw [ambient, if_pos hx, core]

private theorem diskComp (t : I) (g h : G m) (hinv : ∀ y, h.val (g.val y) = y)
    (x : D m) : disk t h (disk t g x) = x := by
  by_cases ht : (t : ℝ) = 0
  · rw [diskZero t h _ ht, diskZero t g _ ht]
  by_cases hx : ‖x.val‖ ≤ (t : ℝ)
  · have hy : ‖(disk t g x).val‖ ≤ (t : ℝ) := by
      rw [diskInside t g x hx]
      exact coreBound t g x.val
    have he : radial t (disk t g x).val = g.val (radial t x.val) := by
      apply Subtype.ext
      rw [radialVal t _ hy, diskInside t g x hx, smul_smul, inv_mul_cancel₀ ht, one_smul]
    apply Subtype.ext
    rw [diskInside t h _ hy, he, hinv, radialVal t _ hx, smul_smul,
      mul_inv_cancel₀ ht, one_smul]
  · rw [diskOutside t g x hx, diskOutside t h x hx]

set_option maxHeartbeats 1000000 in
private theorem continuousDiskFixed (t : I) (g : G m) : Continuous (disk t g) := by
  let k (x : D m) : (I × G m) × D m := ((t, g), x)
  have hk : Continuous k := continuous_const.prodMk continuous_id
  have h := (continuousDisk (m := m)).comp hk
  exact h

private def slice (t : I) (g : G m) : G m :=
  ⟨{ toFun := disk t g
     invFun := disk t (invert g)
     left_inv := diskComp t g (invert g) g.val.symm_apply_apply
     right_inv := diskComp t (invert g) g g.val.apply_symm_apply
     continuous_toFun := continuousDiskFixed t g
     continuous_invFun := continuousDiskFixed t (invert g) },
   fun x hx => diskFix t g x hx⟩

private theorem continuousSlice : Continuous (fun p : I × G m => slice p.1 p.2) := by
  apply continuous_induced_rng.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuousDisk

private theorem sliceZero (g : G m) : slice (0 : I) g = ⟨Homeomorph.refl _, fun _ _ => rfl⟩ := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  exact diskZero 0 g x rfl

private theorem sliceOne (g : G m) : slice (1 : I) g = g := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  have hx : ‖x.val‖ ≤ ((1 : I) : ℝ) := diskNorm x
  have hrad : radial (1 : I) x.val = x := by
    apply Subtype.ext
    rw [radialVal _ _ hx]
    change (1 : ℝ)⁻¹ • x.val = x.val
    simp
  apply Subtype.ext
  change (disk (1 : I) g x).val = (g.val x).val
  rw [diskInside _ _ _ hx, hrad]
  exact one_smul ℝ _

private theorem diskContractible (m : ℕ) : ContractibleSpace (G m) := by
  apply (contractible_iff_id_nullhomotopic (G m)).mpr
  let e : G m := ⟨Homeomorph.refl _, fun _ _ => rfl⟩
  refine ⟨e, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩
  exact { toContinuousMap := ⟨fun p => slice p.1 p.2, continuousSlice⟩
          map_zero_left := sliceZero
          map_one_left := sliceOne }

end

end AlexanderDisk

theorem OMA.solution : OMA.R_mo_510865_R1.H1 := by
  intro m
  exact AlexanderDisk.diskContractible m
