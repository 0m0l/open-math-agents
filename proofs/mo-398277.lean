import OMAStatements.S_mo_398277

open OMA.S_mo_398277
open Set Topology Filter MeasureTheory Matrix Metric
open scoped NNReal ContDiff

namespace OMA.P_mo_398277

private noncomputable def heightMap : Ambient →L[ℝ] Ambient →L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : Ambient →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : Ambient →L[ℝ] ℝ)

private lemma height_apply (a b : Ambient) : heightMap a b = a ⬝ᵥ b := by
  simp [heightMap, dotProduct, ContinuousLinearMap.sum_apply, smul_eq_mul]

private lemma height_self_ne_zero {a : Ambient} (ha : a ≠ 0) : heightMap a a ≠ 0 := by
  rw [height_apply]
  exact fun h => ha (dotProduct_self_eq_zero.mp h)

private lemma heightMap_surjective : Function.Surjective heightMap := by
  intro l
  let v₀ : Ambient := ![1, 0, 0]
  let v₁ : Ambient := ![0, 1, 0]
  let v₂ : Ambient := ![0, 0, 1]
  refine ⟨![l v₀, l v₁, l v₂], ?_⟩
  ext b
  have hb : b 0 • v₀ + b 1 • v₁ + b 2 • v₂ = b := by
    funext i
    fin_cases i <;> simp [v₀, v₁, v₂]
  calc
    heightMap ![l v₀, l v₁, l v₂] b = l (b 0 • v₀ + b 1 • v₁ + b 2 • v₂) := by
      rw [height_apply]
      simp [dotProduct, Fin.sum_univ_three, mul_comm]
    _ = l b := congrArg l hb

private def firstTwo : Ambient →L[ℝ] Coordinates :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

private lemma firstTwo_vec (u : Coordinates) (s : ℝ) :
    firstTwo ![u 0, u 1, s] = u := by
  ext i
  fin_cases i <;> rfl

private theorem apply_columns (D : Coordinates →L[ℝ] Ambient) (v : Coordinates) :
    D v = v 0 • D ![1, 0] + v 1 • D ![0, 1] := by
  have hv : v = v 0 • (![1, 0] : Coordinates) + v 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul]

private noncomputable def normal (X : Coordinates → Ambient) (u : Coordinates) : Ambient :=
  fderiv ℝ X u ![1, 0] ⨯₃ fderiv ℝ X u ![0, 1]

private lemma normal_ne_zero {X : Coordinates → Ambient} {u : Coordinates}
    (hi : Function.Injective (fderiv ℝ X u)) : normal X u ≠ 0 := by
  apply crossProduct_ne_zero_iff_linearIndependent.mpr
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  have h : fderiv ℝ X u ![a, b] = fderiv ℝ X u 0 := by
    rw [map_zero, apply_columns (fderiv ℝ X u) ![a, b]]
    simpa using hab
  have hzero := hi h
  exact ⟨congrFun hzero 0, congrFun hzero 1⟩

private lemma normal_orthogonal (X : Coordinates → Ambient) (u w : Coordinates) (s : ℝ) :
    heightMap (s • normal X u) (fderiv ℝ X u w) = 0 := by
  rw [height_apply, dotProduct_comm, dotProduct_smul, apply_columns, add_dotProduct,
    smul_dotProduct, smul_dotProduct]
  simp [normal]

private lemma height_critical_normal {X : Coordinates → Ambient} {u : Coordinates}
    (hx : DifferentiableAt ℝ X u) (hi : Function.Injective (fderiv ℝ X u))
    (a : Ambient) (ha : fderiv ℝ (fun z => heightMap a (X z)) u = 0) :
    ∃ s : ℝ, a = s • normal X u := by
  have hc : (heightMap a).comp (fderiv ℝ X u) = 0 := by
    rwa [← ((heightMap a).hasFDerivAt.comp u hx.hasFDerivAt).fderiv]
  have hov (v : Coordinates) : a ⬝ᵥ fderiv ℝ X u v = 0 := by
    rw [← height_apply]
    exact DFunLike.congr_fun hc v
  by_contra hn
  push Not at hn
  have hli : LinearIndependent ℝ ![normal X u, a] :=
    (LinearIndependent.pair_iff' (normal_ne_zero hi)).mpr fun s hs => hn s hs.symm
  have hd : normal X u ⨯₃ a ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hli
  apply hd
  simp [normal, cross_cross_eq_smul_sub_smul, dotProduct_comm _ a, hov]

private noncomputable def normalParams (X : Coordinates → Ambient) (z : Ambient) : Ambient :=
  z 2 • normal X (firstTwo z)

private def normalDomain (U : Set Coordinates) : Set Ambient := firstTwo ⁻¹' U

private lemma normalParams_diff {X : Coordinates → Ambient} {U : Set Coordinates}
    (ho : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) :
    ContDiffOn ℝ ∞ (normalParams X) (normalDomain U) := by
  have hd := hX.fderiv_of_isOpen ho (show ∞ + 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have hcol (v : Coordinates) :
      ContDiffOn ℝ ∞ (fun u => fderiv ℝ X u v) U := by fun_prop
  have hn : ContDiffOn ℝ ∞ (normal X) U := by
    rw [contDiffOn_pi]
    intro i
    let A := fun u => fderiv ℝ X u ![1, 0]
    let B := fun u => fderiv ℝ X u ![0, 1]
    have hA : ContDiffOn ℝ ∞ A U := hcol _
    have hB : ContDiffOn ℝ ∞ B U := hcol _
    fin_cases i
    · change ContDiffOn ℝ ∞ (fun u => A u 1 * B u 2 - A u 2 * B u 1) U
      fun_prop
    · change ContDiffOn ℝ ∞ (fun u => A u 2 * B u 0 - A u 0 * B u 2) U
      fun_prop
    · change ContDiffOn ℝ ∞ (fun u => A u 0 * B u 1 - A u 1 * B u 0) U
      fun_prop
  have hcomp : ContDiffOn ℝ ∞ (fun z => normal X (firstTwo z)) (normalDomain U) :=
    hn.comp firstTwo.contDiff.contDiffOn (fun _ hz => hz)
  have hcoord : ContDiff ℝ ∞ (fun z : Ambient => z 2) := by fun_prop
  exact hcoord.contDiffOn.smul hcomp

private lemma height_gradient {X : Coordinates → Ambient} {U : Set Coordinates}
    (ho : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) (a : Ambient) {u : Coordinates} (hu : u ∈ U) :
    fderiv ℝ (fun z => heightMap a (X z)) u = (heightMap a).comp (fderiv ℝ X u) :=
  ((heightMap a).hasFDerivAt.comp u
    ((hX.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt).fderiv

private lemma bad_height_singular {X : Coordinates → Ambient} {U : Set Coordinates}
    (ho : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    (z : Ambient) (hz : z ∈ normalDomain U) {w : Coordinates}
    (hw : w ≠ 0) (hi : Function.Injective (fderiv ℝ X (firstTwo z)))
    (hess : ∀ v, fderiv ℝ (fderiv ℝ (fun u => heightMap (normalParams X z) (X u)))
      (firstTwo z) v w = 0) :
    (fderiv ℝ (normalParams X) z).det = 0 := by
  let u := firstTwo z
  let a := normalParams X z
  let A := normalParams X
  let D := fun y => fderiv ℝ X y w
  let g := fun y => heightMap a (X y)
  have hd := hX.fderiv_of_isOpen ho (show ∞ + 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have hDc : ContDiffOn ℝ ∞ D U := by unfold D; fun_prop
  have hD : DifferentiableAt ℝ D u :=
    (hDc.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have ho' : IsOpen (normalDomain U) := ho.preimage firstTwo.continuous
  have hA : DifferentiableAt ℝ A z :=
    ((normalParams_diff ho hX).contDiffAt (ho'.mem_nhds hz)).differentiableAt (by simp)
  have he : (fun y => fderiv ℝ g y w) =ᶠ[𝓝 u] (fun y => heightMap a (D y)) := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact DFunLike.congr_fun (height_gradient ho hX a hy) w
  have hg : DifferentiableAt ℝ (fderiv ℝ g) u := by
    have hgc : ContDiffAt ℝ ∞ g u :=
      (heightMap a).contDiff.contDiffAt.comp u (hX.contDiffAt (ho.mem_nhds hz))
    exact (hgc.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have hlinear (v : Coordinates) : heightMap a (fderiv ℝ D u v) = 0 := by
    have hv := DFunLike.congr_fun
      (((heightMap a).hasFDerivAt.comp u hD.hasFDerivAt).congr_of_eventuallyEq he).fderiv v
    rw [(hg.hasFDerivAt.clm_apply (hasFDerivAt_const w u)).fderiv] at hv
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply] at hv
    exact hv.symm.trans (hess v)
  have hOrth : (fun y => heightMap (A y) (D (firstTwo y))) = fun _ : Ambient => (0 : ℝ) := by
    funext y
    exact normal_orthogonal X (firstTwo y) w (y 2)
  have hDiff := ((heightMap.hasFDerivAt.comp z hA.hasFDerivAt).clm_apply
    (hD.hasFDerivAt.comp z firstTwo.hasFDerivAt)).fderiv
  have hNull (v : Ambient) : heightMap (fderiv ℝ A z v) (D u) = 0 := by
    simp only [Function.comp_apply, hOrth, fderiv_const_apply] at hDiff
    have hv := DFunLike.congr_fun hDiff.symm v
    change heightMap a (fderiv ℝ D u (firstTwo v)) +
      heightMap (fderiv ℝ A z v) (D u) = 0 at hv
    simpa only [hlinear, zero_add] using hv
  change (fderiv ℝ A z).toLinearMap.det = 0
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hk
  have hs := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)
  obtain ⟨v, hv⟩ := hs (D u)
  have hne : D u ≠ 0 := fun heq => hw (hi (heq.trans (map_zero _).symm))
  exact height_self_ne_zero hne (by
    have hv' : fderiv ℝ A z v = D u := hv
    simpa only [hv'] using hNull v)

private lemma bad_height_null {X : Coordinates → Ambient} {U : Set Coordinates}
    (ho : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    (hi : ∀ u ∈ U, Function.Injective (fderiv ℝ X u)) :
    volume {a : Ambient | ∃ u ∈ U, ¬ MorseAt (fun y => heightMap a (X y)) u} = 0 := by
  let A := normalParams X
  let S := {z ∈ normalDomain U | (fderiv ℝ A z).det = 0}
  have hs : volume (A '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (fun z hz =>
      (((normalParams_diff ho hX).contDiffAt
        ((ho.preimage firstTwo.continuous).mem_nhds hz.1)).differentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hz => hz.2)
  refine measure_mono_null ?_ hs
  rintro a ⟨u, hu, ha⟩
  change ¬ (_ → ∀ w, (∀ v, _) → w = 0) at ha
  push Not at ha
  obtain ⟨hc, w, hess, hw⟩ := ha
  obtain ⟨s, hsa⟩ := height_critical_normal
    ((hX.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)) (hi u hu) a hc
  let z : Ambient := ![u 0, u 1, s]
  have hzu : firstTwo z = u := firstTwo_vec u s
  have hza : A z = a := by simpa [A, normalParams, hzu, z] using hsa.symm
  have hz : z ∈ normalDomain U := by simpa [normalDomain, hzu] using hu
  refine ⟨z, ⟨hz, bad_height_singular ho hX z hz hw (by simpa only [hzu] using hi u hu) ?_⟩, hza⟩
  simpa only [← hzu, ← hza] using hess

private lemma good_height {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace Coordinates M] (e : M → Ambient) (he : SurfaceEmbedding e)
    {V : Set Ambient} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ a ∈ V, ∀ p : M, ∃ q : M, p ∈ (chartAt Coordinates q).source ∧
      MorseAt (fun y => heightMap a (e ((chartAt Coordinates q).symm y)))
        (chartAt Coordinates q p) := by
  classical
  let c := chartAt Coordinates (M := M)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun q => (c q).source)
    (fun q => (c q).open_source) (fun p _ => mem_iUnion.mpr ⟨p, mem_chart_source Coordinates p⟩)
  let bad (q : T) : Set Ambient :=
    {a | ∃ u ∈ (c q).target, ¬ MorseAt (fun y => heightMap a (e ((c q).symm y))) u}
  have hm : volume (⋃ q : T, bad q) = 0 := measure_iUnion_null fun q =>
    bad_height_null (c q).open_target (he.2.1 q) (he.2.2 q)
  obtain ⟨a, haV, ha⟩ : (V \ ⋃ q : T, bad q).Nonempty := by
    by_contra hn
    have hsub : V ⊆ ⋃ q : T, bad q := fun a ha => by
      by_contra hab
      exact hn ⟨a, ha, hab⟩
    exact (hV.measure_pos volume hne).ne'
      (measure_mono_null hsub hm)
  refine ⟨a, haV, fun p => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hT (mem_univ p))
  obtain ⟨hqT, hp⟩ := mem_iUnion.mp hq
  refine ⟨q, hp, ?_⟩
  by_contra hbad
  exact ha (mem_iUnion.mpr ⟨⟨q, hqT⟩, (c q p), (c q).map_source hp, hbad⟩)

private lemma regular_point {h : Ambient → ℝ} (hh : AmbientMorse h) :
    ∃ p, fderiv ℝ h p ≠ 0 := by
  by_contra hn
  push Not at hn
  have hz : (fderiv ℝ h) = fun _ => 0 := funext hn
  have he := hh.2 0 (hn 0) (1 : Ambient)
  have hone : (1 : Ambient) ≠ 0 := by
    intro heq
    have hcoord : (1 : ℝ) = 0 := congrFun heq 0
    exact one_ne_zero hcoord
  apply hone (he fun _ => ?_)
  simp [hz]

private lemma flatten_at {h : Ambient → ℝ} (hh : ContDiff ℝ ∞ h)
    (p b v : Ambient) (hb : heightMap b = fderiv ℝ h p) (hv : heightMap b v = 1) :
    ∃ (g : Ambient → Ambient) (W : Set Ambient),
      IsOpen W ∧ 0 ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
      HasFDerivAt g (ContinuousLinearMap.id ℝ Ambient) 0 ∧
      ∀ y ∈ W, h (g y) = h p + heightMap b y := by
  let k : Ambient → Ambient :=
    fun y => y + (h (p + y) - h p - heightMap b y) • v
  have hk : ContDiff ℝ ∞ k := by unfold k; fun_prop
  have hk0 : k 0 = 0 := by simp [k]
  let I := ContinuousLinearEquiv.refl ℝ Ambient
  have hk' : HasFDerivAt k (I : Ambient →L[ℝ] Ambient) 0 := by
    have ht : HasFDerivAt (fun y : Ambient => p + y) (ContinuousLinearMap.id ℝ Ambient) 0 :=
      (hasFDerivAt_id (0 : Ambient)).const_add p
    have hcomp : HasFDerivAt (fun y => h (p + y)) (heightMap b) 0 := by
      have hh' := (hh.differentiable (by simp) (p + (0 : Ambient))).hasFDerivAt
      rw [hb]
      simpa only [Function.comp_def, add_zero, ContinuousLinearMap.comp_id] using hh'.comp 0 ht
    simpa [k, I] using (hasFDerivAt_id (0 : Ambient)).add
      (((hcomp.sub_const (h p)).sub (heightMap b).hasFDerivAt).smul_const v)
  have hks := hk.contDiffAt.hasStrictFDerivAt' hk' (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  let z := hks.toOpenPartialHomeomorph k
  have htarget : 0 ∈ z.target := by
    simpa only [hk0] using hks.image_mem_toOpenPartialHomeomorph_target
  have hz0 : z.symm 0 = 0 := by
    have h0 : z.symm (k 0) = (0 : Ambient) :=
      z.left_inv hks.mem_toOpenPartialHomeomorph_source
    simpa only [hk0] using h0
  let W := z.target ∩ z.symm ⁻¹' {y | ‖(1 : Ambient →L[ℝ] Ambient) - fderiv ℝ k y‖ < 1}
  have hko : IsOpen {y | ‖(1 : Ambient →L[ℝ] Ambient) - fderiv ℝ k y‖ < 1} :=
    isOpen_lt ((continuous_const.sub (hk.continuous_fderiv (by simp))).norm) continuous_const
  have hWo : IsOpen W := z.continuousOn_invFun.isOpen_inter_preimage z.open_target hko
  have hW0 : 0 ∈ W := by
    refine ⟨htarget, ?_⟩
    change ‖(1 : Ambient →L[ℝ] Ambient) - fderiv ℝ k (z.symm 0)‖ < 1
    rw [hz0, hk'.fderiv]
    simp [I, ContinuousLinearMap.one_def]
  let g : Ambient → Ambient := fun y => p + z.symm y
  have hWc : ContDiffOn ℝ ∞ g W := by
    intro y hy
    have hn : ‖(1 : Ambient →L[ℝ] Ambient) - fderiv ℝ k (z.symm y)‖ < 1 := hy.2
    have hu : IsUnit (fderiv ℝ k (z.symm y)) := by
      simpa using isUnit_one_sub_of_norm_lt_one hn
    obtain ⟨D, hD⟩ := hu
    have hkd : HasFDerivAt z (ContinuousLinearEquiv.ofUnit D : Ambient →L[ℝ] Ambient)
        (z.symm y) := by
      rw [show (ContinuousLinearEquiv.ofUnit D : Ambient →L[ℝ] Ambient) = ↑D from rfl, hD]
      exact (hk.differentiable (by simp) (z.symm y)).hasFDerivAt
    have hc := z.contDiffAt_symm hy.1 hkd (hk.contDiffAt (x := z.symm y))
    exact (contDiffAt_const.add hc).contDiffWithinAt
  have hzi : HasFDerivAt z.symm (ContinuousLinearMap.id ℝ Ambient) 0 := by
    have hs := hks.to_localInverse.hasFDerivAt
    rw [hks.localInverse_def, hk0] at hs
    exact hs
  refine ⟨g, W, hWo, hW0, hWc, hzi.const_add p, fun y hy => ?_⟩
  have hzy : k (z.symm y) = y := z.right_inv hy.1
  have he := congrArg (heightMap b) hzy
  change heightMap b (z.symm y + (h (p + z.symm y) - h p - heightMap b (z.symm y)) • v) =
    heightMap b y at he
  simp only [map_add, map_smul, hv, smul_eq_mul, mul_one] at he
  change h (p + z.symm y) = h p + heightMap b y
  linarith

private lemma morseAt_affine (f : Coordinates → ℝ) {u : Coordinates} {s : ℝ}
    (hs : s ≠ 0) (c : ℝ) (hf : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ f y)
    (hm : MorseAt f u) : MorseAt (fun y => c + s * f y) u := by
  let g := fun y => c + s * f y
  have hD : fderiv ℝ g =ᶠ[𝓝 u] fun y => s • fderiv ℝ f y := by
    filter_upwards [hf] with y hy
    simpa [g, smul_eq_mul] using ((hy.hasFDerivAt.const_smul s).const_add c).fderiv
  have hDD : fderiv ℝ (fderiv ℝ g) u = s • fderiv ℝ (fderiv ℝ f) u := by
    rw [hD.fderiv_eq]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ f) s) u
  intro hc w hw
  have hc' : s • fderiv ℝ f u = 0 := hD.eq_of_nhds.symm.trans hc
  refine hm ((smul_eq_zero.mp hc').resolve_left hs) w fun v => ?_
  have h : fderiv ℝ (fderiv ℝ g) u v w = 0 := hw v
  rw [hDD] at h
  exact (mul_eq_zero.mp h).resolve_left hs

private noncomputable def heightChange (b v a : Ambient) : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient + (heightMap (a - b)).smulRight v

private lemma heightChange_continuous (b v : Ambient) : Continuous (heightChange b v) := by
  have hc : Continuous (fun a => heightMap (a - b)) := by fun_prop
  have hsm := ((ContinuousLinearMap.smulRightL ℝ Ambient Ambient).flip v).continuous.comp hc
  exact continuous_const.add hsm

private lemma heightChange_apply {b v a : Ambient} (hv : heightMap b v = 1) (y : Ambient) :
    heightMap b (heightChange b v a y) = heightMap a y := by
  simp [heightChange, hv]

private lemma small_change_injective {s t : ℝ} (hs : 0 < s) (ht : t ∈ Icc (0 : ℝ) 1)
    {d q : Ambient} (hq : ‖q‖ ≤ (s / 2) * ‖d‖)
    (he : (1 - t + t * s) • d + t • q = 0) : d = 0 := by
  have hcoeff : 0 ≤ 1 - t + t * s := by nlinarith [mul_nonneg ht.1 hs.le, ht.2]
  have hpos : 0 < 1 - t + t * s / 2 := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h]
    · have ht1 := ht.2
      nlinarith [mul_pos h hs]
  have hn : (1 - t + t * s) * ‖d‖ ≤ t * ((s / 2) * ‖d‖) := by
    calc
      (1 - t + t * s) * ‖d‖ = ‖(1 - t + t * s) • d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
      _ = ‖t • q‖ := by rw [eq_neg_of_add_eq_zero_left he, norm_neg]
      _ = t * ‖q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq ht.1
  by_contra hd
  have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd
  nlinarith [mul_pos hpos hnd]

private lemma isotopy_in_ball {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace Coordinates M] (e : M → Ambient) (he : SurfaceEmbedding e)
    (P : Ambient → Ambient) {r s : ℝ} (hs : 0 < s)
    (hsr : ∀ p, s • e p ∈ ball (0 : Ambient) r)
    (hP : ContDiffOn ℝ ∞ P (ball (0 : Ambient) r))
    (hbound : ∀ y ∈ ball (0 : Ambient) r, ‖fderiv ℝ P y‖ ≤ 1 / 2) :
    SmoothIsotopy e (fun t p => (1 - t + t * s) • e p + t • P (s • e p)) := by
  let T : Set Ambient := (fun x : Ambient => s • x) ⁻¹' ball (0 : Ambient) r
  let Pₛ : Ambient → Ambient := fun x => P (s • x)
  let G : ℝ → Ambient → Ambient := fun t y => (1 - t + t * s) • y + t • Pₛ y
  have hTo : IsOpen T := isOpen_ball.preimage (continuous_const_smul s)
  have hPc : ContDiffOn ℝ ∞ Pₛ T :=
    hP.comp (contDiff_id.const_smul s).contDiffOn (fun _ hy => hy)
  have hG (t : ℝ) : ContDiffOn ℝ ∞ (G t) T := by unfold G; fun_prop
  have hmem : MapsTo e univ T := fun p _ => hsr p
  have hPd (y : Ambient) (hy : y ∈ ball (0 : Ambient) r) :
      DifferentiableAt ℝ P y :=
    (hP.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hGi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : InjOn (G t) T := by
    intro x hx y hy hxy
    have hb : ‖Pₛ x - Pₛ y‖ ≤ (s / 2) * ‖x - y‖ := by
      calc
        ‖Pₛ x - Pₛ y‖ ≤ (1 / 2) * ‖s • x - s • y‖ :=
          Convex.norm_image_sub_le_of_norm_fderiv_le hPd hbound (convex_ball _ _) hy hx
        _ = _ := by rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]; ring
    apply sub_eq_zero.mp (small_change_injective hs ht hb ?_)
    have hd : G t x - G t y = 0 := sub_eq_zero.mpr hxy
    simpa only [G, add_sub_add_comm, ← smul_sub] using hd
  have hGdi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Ambient) (hx : x ∈ T) :
      Function.Injective (fderiv ℝ (G t) x) := by
    have hD := (((hPd _ hx).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)).const_smul t)
    have hGD : HasFDerivAt (G t)
        ((1 - t + t * s) • ContinuousLinearMap.id ℝ Ambient +
          t • (fderiv ℝ P (s • x)).comp (s • ContinuousLinearMap.id ℝ Ambient)) x :=
      ((hasFDerivAt_id x).const_smul (1 - t + t * s)).add hD
    rw [hGD.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    intro d hd
    change (1 - t + t * s) • d + t • fderiv ℝ P (s • x) (s • d) = 0 at hd
    refine small_change_injective hs ht ?_ hd
    calc
      ‖fderiv ℝ P (s • x) (s • d)‖ ≤ ‖fderiv ℝ P (s • x)‖ * ‖s • d‖ :=
        (fderiv ℝ P (s • x)).le_opNorm _
      _ ≤ (1 / 2) * ‖s • d‖ := mul_le_mul_of_nonneg_right (hbound _ hx) (norm_nonneg _)
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; ring
  change SmoothIsotopy e (fun t => G t ∘ e)
  refine ⟨?_, ?_, ?_⟩
  · funext p
    simp [G]
  · intro t ht
    have hcont : Continuous (G t ∘ e) :=
      continuousOn_univ.mp ((hG t).continuousOn.comp he.1.continuous.continuousOn hmem)
    have hinj : Function.Injective (G t ∘ e) :=
      fun x y hxy => he.1.injective (hGi t ht (hsr x) (hsr y) hxy)
    refine ⟨(hcont.isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
    · intro q
      exact (hG t).comp (he.2.1 q) (fun x _ => hsr ((chartAt Coordinates q).symm x))
    · intro q x hx
      let c := chartAt Coordinates q
      let X := e ∘ c.symm
      have hDX : DifferentiableAt ℝ X x :=
        ((he.2.1 q).contDiffAt (c.open_target.mem_nhds hx)).differentiableAt (by simp)
      have hDG : DifferentiableAt ℝ (G t) (X x) :=
        ((hG t).contDiffAt (hTo.mem_nhds (hsr (c.symm x)))).differentiableAt (by simp)
      change Function.Injective (fderiv ℝ (G t ∘ X) x)
      rw [(hDG.hasFDerivAt.comp x hDX.hasFDerivAt).fderiv]
      exact (hGdi t ht (X x) (hsr (c.symm x))).comp (he.2.2 q x hx)
  · intro q
    let c := chartAt Coordinates q
    let S := Icc (0 : ℝ) 1 ×ˢ c.target
    let X := fun z : ℝ × Coordinates => e (c.symm z.2)
    have hX : ContDiffOn ℝ ∞ X S :=
      (he.2.1 q).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
    have hPX : ContDiffOn ℝ ∞ (fun z : ℝ × Coordinates => Pₛ (X z)) S :=
      hPc.comp hX (fun y _ => hsr (c.symm y.2))
    change ContDiffOn ℝ ∞
      (fun z : ℝ × Coordinates => (1 - z.1 + z.1 * s) • X z + z.1 • Pₛ (X z)) S
    have ht : ContDiffOn ℝ ∞ (fun z : ℝ × Coordinates => z.1) S := contDiff_fst.contDiffOn
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × Coordinates => 1 - z.1 + z.1 * s) S := by
      fun_prop
    exact (hc.smul hX).add (ht.smul hPX)

private theorem solve {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace Coordinates M] (e : M → Ambient) (he : SurfaceEmbedding e)
    (h : Ambient → ℝ) (hh : AmbientMorse h) :
    ∃ F : ℝ → M → Ambient, SmoothIsotopy e F ∧ SurfaceMorse (h ∘ F 1) := by
  obtain ⟨p, hp⟩ := regular_point hh
  obtain ⟨b, hb⟩ := heightMap_surjective (fderiv ℝ h p)
  obtain ⟨w, hw⟩ : ∃ w : Ambient, heightMap b w ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hp (hb.symm.trans (ContinuousLinearMap.ext hn))
  let v := (heightMap b w)⁻¹ • w
  have hv : heightMap b v = 1 := by simp [v, hw]
  obtain ⟨g, W, hW, hW0, hg, hg', hflat⟩ := flatten_at hh.1 p b v hb hv
  let V := {a : Ambient | ‖heightChange b v a - ContinuousLinearMap.id ℝ Ambient‖ < 1 / 4}
  have hVo : IsOpen V := isOpen_lt (((heightChange_continuous b v).sub continuous_const).norm)
    continuous_const
  have hbV : b ∈ V := by simp [V, heightChange]
  obtain ⟨a, haV, ha⟩ := good_height e he hVo ⟨b, hbV⟩
  let B := heightChange b v a
  let U : Set Ambient := B ⁻¹' W
  have hU : IsOpen U := hW.preimage B.continuous
  have hU0 : 0 ∈ U := by simpa [U] using hW0
  let P : Ambient → Ambient := fun y => g (B y) - y
  have hP : ContDiffOn ℝ ∞ P U :=
    (hg.comp B.contDiff.contDiffOn (fun _ hy => hy)).sub contDiff_id.contDiffOn
  have hP0 : fderiv ℝ P 0 = B - ContinuousLinearMap.id ℝ Ambient := by
    have hgc : HasFDerivAt g (ContinuousLinearMap.id ℝ Ambient) (B 0) := by simpa using hg'
    have hd := ((hgc.comp 0 B.hasFDerivAt).sub (hasFDerivAt_id 0)).fderiv
    change fderiv ℝ P 0 = (ContinuousLinearMap.id ℝ Ambient).comp B -
      ContinuousLinearMap.id ℝ Ambient at hd
    simpa only [ContinuousLinearMap.id_comp] using hd
  have hsmall : {y | ‖fderiv ℝ P y‖ < (1 / 2 : ℝ)} ∈ 𝓝 (0 : Ambient) := by
    have hc := (hP.contDiffAt (hU.mem_nhds hU0)).continuousAt_fderiv
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine hc.norm (gt_mem_nhds ?_)
    change ‖fderiv ℝ P 0‖ < 1 / 2
    rw [hP0]
    exact lt_trans haV (by norm_num)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hU0) hsmall)
  obtain ⟨R, hR, hRe⟩ := (isCompact_range he.1.continuous).isBounded.exists_pos_norm_lt
  let s := r / R
  have hs : 0 < s := div_pos hr hR
  have hsr (x : M) : s • e x ∈ ball (0 : Ambient) r := by
    have h := hRe (e x) (mem_range_self x)
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    calc
      s * ‖e x‖ < s * R := mul_lt_mul_of_pos_left h hs
      _ = r := div_mul_cancel₀ r hR.ne'
  let F : ℝ → M → Ambient := fun t x => (1 - t + t * s) • e x + t • P (s • e x)
  have hF : SmoothIsotopy e F :=
    isotopy_in_ball e he P hs hsr (hP.mono fun y hy => (hrsub hy).1)
      (fun y hy => (hrsub hy).2.le)
  have hEnd (x : M) : h (F 1 x) = h p + s * heightMap a (e x) := by
    have h1 : F 1 x = g (B (s • e x)) := by simp [F, P]
    have hx : B (s • e x) ∈ W := (hrsub (hsr x)).1
    rw [h1, hflat _ hx, heightChange_apply hv, map_smul, smul_eq_mul]
  refine ⟨F, hF, ?_, ?_⟩
  · intro q
    exact hh.1.comp_contDiffOn ((hF.2.1 1 (by simp)).2.1 q)
  · intro x
    obtain ⟨q, hq, hm⟩ := ha x
    refine ⟨q, hq, ?_⟩
    let c := chartAt Coordinates q
    have heq : (h ∘ F 1) ∘ c.symm =
        fun y => h p + s * heightMap a (e (c.symm y)) := funext fun y => hEnd (c.symm y)
    change MorseAt ((h ∘ F 1) ∘ c.symm) (c x)
    rw [heq]
    apply morseAt_affine _ hs.ne' _ _ hm
    filter_upwards [c.open_target.mem_nhds (c.map_source hq)] with y hy
    exact (heightMap a).differentiableAt.comp y
      (((he.2.1 q).contDiffAt (c.open_target.mem_nhds hy)).differentiableAt (by simp))

end OMA.P_mo_398277

theorem OMA.solution : type_of% @OMA.S_mo_398277.main := by
  intro M _ _ _ _ e he h hh
  exact OMA.P_mo_398277.solve e he h hh
