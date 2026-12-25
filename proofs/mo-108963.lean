import OMAStatements.S_mo_108963

open OMA.S_mo_108963
open Set Filter Topology
open scoped ContDiff

namespace OMA.P_mo_108963

lemma base_radius (x : ℝ) : radiusSq (base x) = 1 := by
  simpa [radiusSq, base, add_comm] using Real.sin_sq_add_cos_sq x

lemma base_derivative (x : ℝ) : HasDerivAt base (rotate (base x)) x :=
  (Real.hasDerivAt_cos x).prodMk (Real.hasDerivAt_sin x)

lemma base_in_target (x : ℝ) : base x ∈ punctured := by
  change 0 < radiusSq (base x)
  rw [base_radius]
  norm_num

lemma radius_smul (r : ℝ) (p : Point) : radiusSq (r • p) = r ^ 2 * radiusSq p := by
  simp [radiusSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma radial_derivative {G : ℝ → Point} {v : Point} {x : ℝ} (h : HasDerivAt G v x) :
    HasDerivAt (fun y => radiusSq (G y)) (2 * dot (G x) v) x := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := G x)).comp_hasDerivAt x h
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := G x)).comp_hasDerivAt x h
  convert (h₁.fun_pow 2).add (h₂.fun_pow 2) using 1
  all_goals
    first
    | rfl
    | simp [dot, Function.comp_def, ContinuousLinearMap.fst, ContinuousLinearMap.snd] <;> ring

lemma passes : PassesTest base := by
  intro b hb x
  let p := base x
  let q := rotate p
  let B : ℝ → Point := fun r => b (r • p)
  let V : ℝ → Point := fun r => (r ^ 2 - 1) ^ 2 • p + r ^ 2 • q
  have hp : radiusSq p = 1 := base_radius x
  have ho : IsOpen punctured := by
    apply isOpen_lt continuous_const
    unfold radiusSq
    fun_prop
  have hb' := ((hb.1.contDiffAt (ho.mem_nhds (base_in_target x))).differentiableAt
    (by simp)).hasFDerivAt
  have hB : HasDerivAt B (fderiv ℝ b p p) 1 := by
    have hr : HasDerivAt (fun r : ℝ => r • p) p 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p
    exact hb'.comp_hasDerivAt_of_eq 1 hr (one_smul ℝ p).symm
  have hV : HasDerivAt V ((2 : ℝ) • q) 1 := by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) 2 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).fun_pow 2
    have hflat : HasDerivAt (fun r : ℝ => (r ^ 2 - 1) ^ 2) 0 1 := by
      simpa using (hsq.sub_const 1).fun_pow 2
    simpa [V, Pi.add_def] using (hflat.smul_const p).add (hsq.smul_const q)
  have hzero : (fun r => dot (B r) (V r)) =ᶠ[𝓝 (1 : ℝ)] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hr' : r ≠ 0 := ne_of_gt hr
    have hrad : radiusSq (r • p) = r ^ 2 := by rw [radius_smul, hp, mul_one]
    have hmem : r • p ∈ punctured := by
      change 0 < radiusSq (r • p)
      rw [hrad]
      positivity
    have hfield : field (r • p) = r • V r := by
      unfold field V q rotate
      rw [hrad]
      ext <;> simp [smul_eq_mul] <;> ring
    have hz := hb.2 _ hmem
    rw [hfield] at hz
    have hmul : r * dot (B r) (V r) = 0 := by
      unfold B dot
      simp [dot, smul_eq_mul] at hz
      linear_combination hz
    exact (mul_eq_zero.mp hmul).resolve_left hr'
  have hval : V 1 = q := by simp [V]
  have hbq : dot (b p) q = 0 := by
    simpa [B, hval] using hzero.eq_of_nhds
  have hB₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := B 1)).comp_hasDerivAt 1 hB
  have hB₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := B 1)).comp_hasDerivAt 1 hB
  have hV₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := V 1)).comp_hasDerivAt 1 hV
  have hV₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := V 1)).comp_hasDerivAt 1 hV
  have hd := ((hB₁.mul hV₁).add (hB₂.mul hV₂)).congr_of_eventuallyEq hzero.symm
  have hz := hd.unique (hasDerivAt_const 1 (0 : ℝ))
  change dot (fderiv ℝ b p p) (deriv base x) + dot (b p) (deriv base x) = 0
  rw [(base_derivative x).deriv]
  change dot (fderiv ℝ b p p) q + dot (b p) q = 0
  rw [hbq, add_zero]
  simp [hval, B, smul_eq_mul, dot] at hz hbq ⊢
  linear_combination hz - 2 * hbq

lemma no_radial_deformation : ¬ IsDeformationVelocity base := by
  rintro ⟨U, F, hU, h0, hF, hbase, hperiodic, htangent, hvelocity⟩
  let S := U ×ˢ (univ : Set ℝ)
  have hS : IsOpen S := hU.prod isOpen_univ
  let D : Point → Point := fun z => fderiv ℝ F z (0, 1)
  have hD : ContinuousOn D S :=
    (hF.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const
  have hslice (t x : ℝ) (ht : t ∈ U) : HasDerivAt (fun y => F (t, y)) (D (t, x)) x := by
    have hz : (t, x) ∈ S := ⟨ht, mem_univ x⟩
    have hf := ((hF.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    exact hf.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  have hD0 (x : ℝ) : D (0, x) ≠ 0 := by
    have heq : base =ᶠ[𝓝 x] fun y => F (0, y) := Eventually.of_forall fun y => (hbase y).symm
    have he : D (0, x) = rotate (base x) :=
      ((hslice 0 x h0).congr_of_eventuallyEq heq).unique
        (base_derivative x)
    rw [he]
    intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp [rotate] at h₁ h₂
    simpa [radiusSq, h₁, h₂] using base_radius x
  let K := Icc (0 : ℝ) period
  have hKopen : IsOpen (S ∩ D ⁻¹' ({0} : Set Point)ᶜ) :=
    hD.isOpen_inter_preimage hS isClosed_singleton.isOpen_compl
  obtain ⟨W, A, hW, _, h0W, hKA, hWA⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc (a := 0) (b := period)) hKopen
      (by rintro ⟨t, x⟩ ⟨ht, _⟩; simp only [mem_singleton_iff] at ht; subst t
          exact ⟨⟨h0, mem_univ x⟩, hD0 x⟩)
  have hnear : (fun t => radiusSq (F (t, 0))) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
    filter_upwards [hW.mem_nhds (h0W (mem_singleton 0))] with t ht
    have hpos : 0 < period := by unfold period; positivity
    have h0K : 0 ∈ K := ⟨le_rfl, hpos.le⟩
    have htU : t ∈ U := (hWA (show (t, 0) ∈ W ×ˢ A from ⟨ht, hKA h0K⟩)).1.1
    let g : ℝ → ℝ := fun x => (radiusSq (F (t, x)) - 1) ^ 2
    have hg : Continuous g := continuous_iff_continuousAt.mpr fun x =>
      (((radial_derivative (hslice t x htU)).sub_const 1).fun_pow 2).continuousAt
    have hper : Function.Periodic g period := fun x => by simp only [g, hperiodic t htU x]
    obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0K⟩ hg.continuousOn
    have hmax : IsLocalMax g x := by
      apply IsMaxOn.isLocalMax (s := univ) _ (by simp)
      apply isMaxOn_iff.mpr
      intro y _
      have hy : g y ∈ g '' K := by
        rw [show g '' K = range g by simpa [K] using hper.image_Icc hpos 0]
        exact mem_range_self y
      obtain ⟨z, hz, he⟩ := hy
      rw [← he]
      exact isMaxOn_iff.mp hm z hz
    let p := F (t, x)
    obtain ⟨hp, a, ha⟩ := htangent t htU x
    have ha' : D (t, x) = a • field p := ha
    have han : a ≠ 0 := by
      intro he
      have hn : D (t, x) ≠ 0 := (hWA (show (t, x) ∈ W ×ˢ A from ⟨ht, hKA hx⟩)).2
      exact hn (by simp [ha', he])
    have hd := hmax.hasDerivAt_eq_zero (((radial_derivative (hslice t x htU)).sub_const 1).fun_pow 2)
    have hdot : dot p (a • field p) = a * (radiusSq p - 1) ^ 2 * radiusSq p := by
      simp [dot, field, radiusSq, smul_eq_mul]
      ring
    have hd' : 2 * (radiusSq p - 1) * (2 * dot p (D (t, x))) = 0 := by
      simpa [p] using hd
    rw [ha', hdot] at hd'
    have hp' : radiusSq p ≠ 0 := ne_of_gt hp
    have hrad : radiusSq p = 1 := by
      by_contra h
      have hne := sub_ne_zero.mpr h
      exact (mul_ne_zero (mul_ne_zero (by norm_num) hne)
        (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero han (pow_ne_zero 2 hne)) hp'))) hd'
    have hle := isMaxOn_iff.mp hm 0 h0K
    change (radiusSq (F (t, 0)) - 1) ^ 2 ≤ (radiusSq p - 1) ^ 2 at hle
    rw [hrad] at hle
    exact sub_eq_zero.mp ((sq_nonpos_iff _).mp (by simpa using hle))
  have hd := (radial_derivative (hvelocity 0)).congr_of_eventuallyEq hnear.symm
  have hz := hd.unique (hasDerivAt_const 0 (1 : ℝ))
  norm_num [hbase, dot, base] at hz

end OMA.P_mo_108963

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108963.main) := by
  intro h
  apply OMA.P_mo_108963.no_radial_deformation
  apply h base _ _ OMA.P_mo_108963.passes
  · unfold base
    fun_prop
  · intro x
    simp [base, period, Real.cos_add_two_pi, Real.sin_add_two_pi]
