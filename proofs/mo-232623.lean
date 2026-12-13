import OMAStatements.S_mo_232623

open scoped ContDiff Manifold
open Filter Set Topology OMA.S_mo_232623
namespace OMAwork
abbrev F (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev C (n : ℕ) := ComplexModel n
abbrev AF (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := ContinuousAlternatingMap ℝ V ℝ (Fin 2)
abbrev ND {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : AF V) := ∀ v, (∀ w, b ![v,w] = 0) → v = 0
abbrev Good {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : AF V) (J : V →L[ℝ] V) :=
  (∀ v, J (J v) = -v) ∧ (∀ v w, b ![J v,J w] = b ![v,w]) ∧ ∀ v, v ≠ 0 → 0 < b ![v,J v]

theorem vec2_eta {W : Type*} (f : Fin 2 → W) : ![f 0,f 1] = f := by
  ext i; fin_cases i <;> rfl
@[simp] theorem vec2_comp {W X : Type*} (f : W → X) (v w : W) : f ∘ ![v,w] = ![f v,f w] := by
  ext i; fin_cases i <;> rfl

theorem pull2 {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : AF W) (L : V →L[ℝ] W) (v w : V) : b.compContinuousLinearMap L ![v,w] = b ![L v,L w] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,vec2_comp]

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
open ContinuousLinearMap ContinuousAlternatingMap
noncomputable def cur : AF V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  (compL ℝ V (V [⋀^Fin 1]→L[ℝ] ℝ) (V →L[ℝ] ℝ)
    (ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      curryLeftLI.toContinuousLinearMap
@[simp] theorem cur_apply (b : AF V) (v w : V) : cur b v w = b ![v,w] := by
  simp [cur, curryLeft_apply_apply]
  congr 1
  ext i; fin_cases i <;> rfl

theorem bskew (b : AF V) (v w : V) : b ![v,w] = -b ![w,v] := by
  have h := b.toAlternatingMap.map_swap ![w,v] (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have he : ![w,v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v,w] := by ext i; fin_cases i <;> rfl
  rw [he] at h
  exact h
@[simp] theorem bzero_left (b : AF V) (w : V) : b ![0,w] = 0 := by
  rw [← cur_apply, _root_.map_zero]
  rfl

noncomputable def dualEq [FiniteDimensional ℝ V] (b : AF V) (hb : ND b) : V ≃L[ℝ] (V →L[ℝ] ℝ) := by
  have hi : Function.Injective (cur b) := by
    intro x y h
    apply sub_eq_zero.mp
    apply hb
    intro w
    rw [← cur_apply, map_sub, h, sub_self]
    simp
  have hn : Module.finrank ℝ (V →L[ℝ] ℝ) = Module.finrank ℝ V :=
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ] (V →L[ℝ] ℝ)).finrank_eq.symm.trans Subspace.dual_finrank_eq
  exact (LinearEquiv.ofBijective (cur b).toLinearMap ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn.symm).mp hi⟩).toContinuousLinearEquiv
@[simp] theorem dualEq_apply [FiniteDimensional ℝ V] (b : AF V) (hb : ND b) (v : V) : dualEq b hb v = cur b v := rfl

noncomputable def unc : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] AF V :=
  (2⁻¹ : ℝ) • (alternatizeUncurryFinCLM ℝ V ℝ).comp
    (compL ℝ V (V →L[ℝ] ℝ) (V [⋀^Fin 1]→L[ℝ] ℝ)
      (ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap)
@[simp] theorem unc_apply (G : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) : unc G ![v,w] = (G v w - G w v) / 2 := by
  have h : Fin.removeNth 1 ![v,w] 0 = v := rfl
  simp [unc, alternatizeUncurryFin_apply, Fin.sum_univ_two, h]
  ring

theorem pull_smooth (b : AF V) : ContDiff ℝ ω (fun L : V →L[ℝ] V => b.compContinuousLinearMap L) := by
  have he : (fun L : V →L[ℝ] V => b.compContinuousLinearMap L) =
      fun L => unc ((compL ℝ V V ℝ).flip L ∘SL cur b ∘SL L) := by
    funext L
    ext f
    rw [← vec2_eta f]
    simp only [unc_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, compL_apply,
      cur_apply, compContinuousLinearMap_apply, vec2_comp]
    rw [bskew b (L (f 1)) (L (f 0))]
    ring
  rw [he]
  exact unc.contDiff.comp ((compL ℝ V V ℝ).flip.contDiff.clm_comp (contDiff_const.clm_comp contDiff_id))

theorem near_congr [FiniteDimensional ℝ V] (b : AF V) (hb : ND b) :
    ∃ L : AF V → V →L[ℝ] V, ContDiffAt ℝ ω L b ∧ L b = 1 ∧
      ∀ᶠ c in 𝓝 b, b.compContinuousLinearMap (L c) = c := by
  let D := dualEq b hb
  let T : AF V →L[ℝ] V →L[ℝ] V := (2⁻¹ : ℝ) •
    (compL ℝ V (V →L[ℝ] ℝ) V D.symm.toContinuousLinearMap).comp cur
  let g : AF V → V →L[ℝ] V := fun c => 1 + T c
  let f : AF V → AF V := fun c => b.compContinuousLinearMap (g c)
  have hD (c : AF V) (v w : V) : b ![T c v,w] = (2⁻¹ : ℝ) * c ![v,w] := by
    rw [← cur_apply, ← dualEq_apply b hb]
    change D ((2⁻¹ : ℝ) • D.symm (cur c v)) w = _
    rw [map_smul, D.apply_symm_apply]
    simp
  have h0 : g 0 = 1 := by simp [g]
  have hfb : f 0 = b := by
    change b.compContinuousLinearMap (g 0) = b
    rw [h0]; ext z; rfl
  have hg : HasFDerivAt g T 0 := by
    simpa [g] using (T.hasFDerivAt (x := (0 : AF V))).const_add (1 : V →L[ℝ] V)
  have hF := hasStrictFDerivAt_compContinuousLinearMap (b, g 0)
  have hraw := hF.hasFDerivAt.comp (0 : AF V) ((hasFDerivAt_const (x := (0 : AF V)) b).prodMk hg)
  have hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ (AF V)).toContinuousLinearMap 0 := by
    have he : (ContinuousLinearEquiv.refl ℝ (AF V)).toContinuousLinearMap =
        ((compContinuousLinearMapCLM (g 0)).coprod (b.fderivCompContinuousLinearMap (g 0))) ∘SL ((0 : AF V →L[ℝ] AF V).prod T) := by
      apply ContinuousLinearMap.ext
      intro c
      apply ContinuousAlternatingMap.ext
      intro u
      rw [← vec2_eta u]
      simp [h0, fderivCompContinuousLinearMap_apply, Fin.sum_univ_two]
      have e0 (v w : V) : (fun j => Function.update (fun _ : Fin 2 => (1 : V →L[ℝ] V)) 0 (T c) j (![v,w] j)) = ![T c v,w] := by
        ext j; fin_cases j <;> simp [Function.update]
      have e1 (v w : V) : (fun j => Function.update (fun _ : Fin 2 => (1 : V →L[ℝ] V)) 1 (T c) j (![v,w] j)) = ![v,T c w] := by
        ext j; fin_cases j <;> simp [Function.update]
      rw [e0,e1,hD,bskew b (u 0) (T c (u 1)),hD,bskew c (u 1) (u 0)]
      ring
    rw [he]
    exact hraw
  have hs : ContDiff ℝ ω f := (pull_smooth b).comp (contDiff_const.add T.contDiff)
  let inv := hs.contDiffAt.localInverse hd (by simp)
  refine ⟨g ∘ inv, ?_, ?_, ?_⟩
  · rw [← hfb]
    exact (contDiff_const.add T.contDiff).comp_contDiffAt _ (hs.contDiffAt.to_localInverse hd (by simp))
  · have hi : inv (f 0) = 0 := hs.contDiffAt.localInverse_apply_image hd (by simp)
    change g (inv b) = 1
    rw [← hfb, hi, h0]
  · have hi : ∀ᶠ c in 𝓝 (f 0), f (inv c) = c := HasStrictFDerivAt.eventually_right_inverse _
    rw [hfb] at hi
    exact hi
end

theorem nearCompat {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {b : AF V} {J : V →L[ℝ] V} (hJ : Good b J) :
    ∃ (O : Set (AF V)) (K : AF V → V →L[ℝ] V), IsOpen O ∧ b ∈ O ∧
      ContDiffOn ℝ ∞ K O ∧ ∀ c ∈ O, Good c (K c) := by
  obtain ⟨L,hL,hLb,hrel⟩ := near_congr b (fun v hv => by by_contra h; exact (ne_of_gt (hJ.2.2 v h)) (hv _))
  let K : AF V → V →L[ℝ] V := fun c => Ring.inverse (L c) * J * L c
  have hs : ContDiffAt ℝ ω K b := by
    have hh : ContDiffAt ℝ ω (Ring.inverse : (V →L[ℝ] V) → V →L[ℝ] V) (L b) := by
      rw [hLb]; exact contDiffAt_ringInverse ℝ 1
    exact ((hh.comp b hL).mul contDiffAt_const).mul hL
  obtain ⟨s, hs', hKs⟩ := hs.contDiffOn (m := ∞) le_top (by simp)
  have hu : ∀ᶠ c in 𝓝 b, IsUnit (L c) := hL.continuousAt (by rw [hLb]; exact Units.nhds 1)
  obtain ⟨O, hO, hOo, hbO⟩ := mem_nhds_iff.mp (inter_mem hs' (inter_mem hrel hu))
  refine ⟨O,K,hOo,hbO,hKs.mono (fun c hc => (hO hc).1),?_⟩
  intro c hc
  obtain ⟨_,he,u,hu⟩ := hO hc
  have hu' : L c = (u : V →L[ℝ] V) := hu.symm
  have hk (v : V) : L c (K c v) = J (L c v) := by
    have h : L c * K c = J * L c := by
      rw [show K c = Ring.inverse (L c) * J * L c from rfl, ← mul_assoc (L c), ← mul_assoc (L c),
          hu', Ring.inverse_unit, Units.mul_inv, one_mul]
    exact DFunLike.congr_fun h v
  have hinj : Function.Injective (L c) := by
    rw [hu']
    intro x y h
    have h' := congrArg (fun z => (↑u⁻¹ : V →L[ℝ] V) z) h
    change ((↑u⁻¹ * ↑u : V →L[ℝ] V) x) = ((↑u⁻¹ * ↑u : V →L[ℝ] V) y) at h'
    simpa using h'
  have heval (v w : V) : c ![v,w] = b ![L c v,L c w] := by
    simpa only [pull2] using congrArg (fun k : AF V => k ![v,w]) (show _ = c from he).symm
  refine ⟨?_, ?_, ?_⟩
  · intro v; apply hinj; rw [hk,hk,hJ.1,map_neg]
  · intro v w; rw [heval,hk,hk,hJ.2.1,heval]
  · intro v hv; rw [heval,hk]
    exact hJ.2.2 _ (fun h => hv (hinj (h.trans (map_zero _).symm)))

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
open ContinuousLinearMap
noncomputable def fstP (P : W ≃L[ℝ] V × V) : W →L[ℝ] V := fst ℝ V V ∘SL P.toContinuousLinearMap
noncomputable def sndP (P : W ≃L[ℝ] V × V) : W →L[ℝ] V := snd ℝ V V ∘SL P.toContinuousLinearMap
noncomputable def splitForm (P : W ≃L[ℝ] V × V) (b c : AF V) : AF W :=
  b.compContinuousLinearMap (fstP P) - c.compContinuousLinearMap (sndP P)
@[simp] theorem splitForm_apply (P : W ≃L[ℝ] V × V) (b c : AF V) (v w : W) :
    splitForm P b c ![v,w] = b ![(P v).1,(P w).1] - c ![(P v).2,(P w).2] := by
  simp [splitForm,fstP,sndP,ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem split_smooth_closed (P : W ≃L[ℝ] V × V) {s : Set V} (hs : IsOpen s)
    (b : V → AF V) (hb : ContDiffOn ℝ ∞ b s) (hc : ∀ z ∈ s, extDeriv b z = 0)
    (c : AF V) : ContDiffOn ℝ ∞ (fun z => splitForm P (b (fstP P z)) c) ((fstP P) ⁻¹' s) ∧
    ∀ z ∈ (fstP P) ⁻¹' s, extDeriv (fun y => splitForm P (b (fstP P y)) c) z = 0 := by
  let L := fstP P
  let r : W → AF W := fun x => (b (L x)).compContinuousLinearMap L
  let t : AF W := c.compContinuousLinearMap (sndP P)
  have hr : ContDiffOn ℝ ∞ r (L ⁻¹' s) := by
    change ContDiffOn ℝ ∞ ((ContinuousAlternatingMap.compContinuousLinearMapCLM L : AF V →L[ℝ] AF W) ∘ b ∘ L) _
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM L).contDiff.contDiffOn.comp
      (hb.comp L.contDiff.contDiffOn (mapsTo_preimage _ _)) (mapsTo_univ _ _)
  change ContDiffOn ℝ ∞ (fun x => r x - t) (L ⁻¹' s) ∧ _
  refine ⟨hr.sub contDiffOn_const, fun z hz => ?_⟩
  have hrd : DifferentiableAt ℝ r z := (hr.contDiffAt ((hs.preimage L.continuous).mem_nhds hz)).differentiableAt (by simp)
  have hbd : DifferentiableAt ℝ b (L z) := (hb.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hd : extDeriv r z = 0 := by
    have h := extDeriv_pullback (x := z) (f := ⇑L) hbd L.contDiff.contDiffAt (r := ω) le_top
    have hf : fderiv ℝ (⇑L) = fun _ => L := funext (fun y => L.fderiv)
    rw [hf, hc (L z) hz] at h
    exact h.trans (map_zero (ContinuousAlternatingMap.compContinuousLinearMapCLM L))
  have he := extDeriv_fun_add (x := z) hrd (differentiableAt_const (-t))
  change extDeriv (fun y => r y + (-t)) z = 0
  rw [he,hd]
  simp [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
end

section
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
open ContinuousLinearMap
noncomputable def mix : (V × V) ≃L[ℝ] (V × V) :=
  (show (V × V) ≃ₗ[ℝ] (V × V) from
    { toFun := fun p => (p.1+p.2,p.1-p.2)
      invFun := fun p => ((2⁻¹ : ℝ) • (p.1+p.2), (2⁻¹ : ℝ) • (p.1-p.2))
      left_inv := by intro p; apply Prod.ext <;> dsimp <;> module
      right_inv := by intro p; apply Prod.ext <;> dsimp <;> module
      map_add' := by intro p q; apply Prod.ext <;> simp <;> abel
      map_smul' := by intro a p; apply Prod.ext <;> simp [smul_add, smul_sub] }).toContinuousLinearEquiv
noncomputable def swapNeg : (V × V) →L[ℝ] V × V := (snd ℝ V V).prod (-(fst ℝ V V))

theorem const_compatible (P : W ≃L[ℝ] V × V) (b : AF V) (hbn : ND b) : ∃ J : W →L[ℝ] W, Good (splitForm P b b) J := by
  let D := dualEq b hbn
  let R := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv
  let A := D.trans R.symm
  have ha (v w : V) : inner ℝ (A v) w = b ![v,w] := by
    rw [← InnerProductSpace.toDual_apply_apply]
    change R (R.symm (D v)) w = _
    rw [R.apply_symm_apply]; simp [D]
  let L := (P.trans mix).trans ((ContinuousLinearEquiv.refl ℝ V).prodCongr A)
  have hl (v : W) : L v = ((P v).1+(P v).2,A ((P v).1-(P v).2)) := rfl
  have hb (v w : W) : splitForm P b b ![v,w] = (inner ℝ (L v).2 (L w).1 + inner ℝ (L v).1 (-(L w).2)) / 2 := by
    have hsk (x y : V) : inner ℝ (A x) y = -inner ℝ (A y) x := by
      simpa only [ha] using bskew b x y
    simp only [splitForm_apply, ← ha, hl, inner_neg_right]
    rw [real_inner_comm (A ((P w).1-(P w).2)) ((P v).1+(P v).2), hsk ((P w).1-(P w).2) ((P v).1+(P v).2)]
    simp only [inner_sub_right,inner_add_left,map_add,map_sub,inner_sub_left,inner_add_right]
    ring
  let J : W →L[ℝ] W := L.symm.toContinuousLinearMap ∘SL swapNeg ∘SL L.toContinuousLinearMap
  have hj (v : W) : L (J v) = ((L v).2,-(L v).1) := by
    change L (L.symm (swapNeg (L v))) = _
    rw [L.apply_symm_apply]; rfl
  refine ⟨J, ?_, ?_, ?_⟩
  · intro v; apply L.injective; rw [hj,hj,map_neg]; rfl
  · intro v w; rw [hb,hb,hj,hj]; simp only [inner_neg_left,inner_neg_right,neg_neg]; ring
  · intro v hv
    have hne : L v ≠ 0 := fun h => hv (L.map_eq_zero_iff.mp h)
    rw [hb,hj]
    simp only [neg_neg, real_inner_self_eq_norm_sq]
    by_cases h : (L v).1 = 0
    · have he : (L v).2 ≠ 0 := fun e => hne (Prod.ext h e)
      have hp := norm_pos_iff.mpr he
      simp only [h,norm_zero]
      positivity
    · have hp := norm_pos_iff.mpr h
      positivity
end

noncomputable def complexProd (n : ℕ) : C n ≃L[ℝ] F n × F n := by
  apply LinearEquiv.toContinuousLinearEquiv
  apply LinearEquiv.ofFinrankEq
  rw [Module.finrank_prod, finrank_euclideanSpace, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  simp
  omega

section
variable {ι E : Type*} [NormedAddCommGroup E]
variable (U : ι → TopologicalSpace.Opens E) (hU : ∀ i, Nonempty (U i))
abbrev Cover := Σ i, U i
noncomputable def coverChart (i : ι) : OpenPartialHomeomorph (Cover U) E :=
  ((U i).openPartialHomeomorphSubtypeCoe (hU i)).lift_openEmbedding
    (f := fun x : U i => (⟨i,x⟩ : Cover U)) (IsOpenEmbedding.sigmaMk (σ := fun i => ↥(U i)))
@[simp] theorem coverChart_target (i : ι) : (coverChart U hU i).target = U i := by simp [coverChart]
@[simp] theorem coverChart_source (i : ι) (x : Cover U) : x ∈ (coverChart U hU i).source ↔ x.1 = i := by
  rw [coverChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  simp only [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source, image_univ, mem_range]
  constructor
  · rintro ⟨y,rfl⟩; rfl
  · rcases x with ⟨j,y⟩; rintro rfl; exact ⟨y,rfl⟩
@[simp] theorem coverChart_apply (x : Cover U) : coverChart U hU x.1 x = x.2.val := by
  rcases x with ⟨i,x⟩; simp [coverChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
@[simp] theorem coverChart_symm (i : ι) {z : E} (hz : z ∈ U i) : (coverChart U hU i).symm z = ⟨i,⟨z,hz⟩⟩ := by
  simpa only [coverChart_apply U hU (⟨i,⟨z,hz⟩⟩ : Cover U)] using
    (coverChart U hU i).left_inv (x := ⟨i,⟨z,hz⟩⟩) (by simp)
noncomputable abbrev coverSpace : ChartedSpace E (Cover U) where
  atlas := range (coverChart U hU)
  chartAt x := coverChart U hU x.1
  mem_chart_source x := by simp
  chart_mem_atlas x := mem_range_self x.1
variable [NormedSpace ℝ E]
theorem coverManifold : letI := coverSpace U hU; IsManifold (𝓘(ℝ,E)) ∞ (Cover U) := by
  let := coverSpace U hU
  apply isManifold_of_contDiffOn
  rintro e e' ⟨i,rfl⟩ ⟨j,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,range_id,inter_univ,preimage_id]
  apply contDiff_id.contDiffOn.congr
  intro y hy
  have hy' := (coverChart U hU i).symm.map_source hy.1
  have hij := (coverChart_source U hU j _).mp hy.2
  change ((coverChart U hU i).symm y).1 = j at hij
  rw [(coverChart_source U hU i _).mp hy'] at hij
  subst j
  exact (coverChart U hU i).right_inv hy.1

theorem coverInvDeriv (i : ι) {z : E} (hz : z ∈ U i) :
    letI := coverSpace U hU
    mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) ((coverChart U hU i).symm : E → Cover U) z = ContinuousLinearMap.id ℝ E := by
  let := coverSpace U hU
  let := coverManifold U hU
  let x : Cover U := ⟨i,⟨z,hz⟩⟩
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,E)) (x := x)
  simp only [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at h
  change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) ((coverChart U hU i).symm : E → Cover U) (coverChart U hU i x) = ContinuousLinearMap.id ℝ E at h
  exact (show coverChart U hU i x = z from coverChart_apply U hU x) ▸ h

theorem coverSmoothEnd (J : ι → E → E →L[ℝ] E) (hJ : ∀ i, ContDiffOn ℝ ∞ (J i) (U i)) :
    letI := coverSpace U hU
    letI := coverManifold U hU
    ContMDiff (𝓘(ℝ,E)).tangent (𝓘(ℝ,E)).tangent ∞
      (fun p : TangentBundle (𝓘(ℝ,E)) (Cover U) =>
        (⟨p.proj, J p.proj.1 p.proj.2.val p.snd⟩ : TangentBundle (𝓘(ℝ,E)) (Cover U))) := by
  let := coverSpace U hU
  let := coverManifold U hU
  intro q
  let I := (𝓘(ℝ,E))
  let f : TangentBundle I (Cover U) → TangentBundle I (Cover U) := fun p => ⟨p.proj,J p.proj.1 p.proj.2.val p.snd⟩
  change ContMDiffAt I.tangent I.tangent ∞ f q
  let e := chartAt (ModelProd E E) q
  have hq : q ∈ e.source := mem_chart_source _ _
  apply ContMDiffOn.contMDiffAt (s := e.source) ?_ (e.open_source.mem_nhds hq)
  have hm : MapsTo f e.source e.source := by
    intro p hp
    change p ∈ (chartAt (ModelProd E E) q).source at hp
    change f p ∈ (chartAt (ModelProd E E) q).source
    simpa only [TangentBundle.mem_chart_source_iff] using hp
  have he (p : TangentBundle I (Cover U)) (hp : p ∈ e.source) : e p = (p.proj.2.val,p.snd) := by
    have hpx := (TangentBundle.mem_chart_source_iff p q).mp hp
    have hi := (coverChart_source U hU q.proj.1 p.proj).mp hpx
    have hh : chartAt E q.proj = chartAt E p.proj := by change coverChart U hU _ = coverChart U hU _; rw [hi]
    apply Prod.ext
    · rw [show (e p).1 = chartAt E q.proj p.proj from TangentBundle.coe_chartAt_fst p q, hh]
      exact coverChart_apply U hU p.proj
    · change (trivializationAt E (TangentSpace I) q.proj p).2 = p.snd
      rw [TangentBundle.trivializationAt_apply, hh]
      exact tangentCoordChange_self (mem_extChartAt_source p.proj)
  let G : E × E → E × E := fun z => (z.1,J q.proj.1 z.1 z.2)
  have hG : ContDiffOn ℝ ∞ G e.target := by
    apply contDiff_fst.contDiffOn.prodMk
    apply ContDiffOn.clm_apply _ contDiff_snd.contDiffOn
    apply (hJ q.proj.1).comp contDiff_fst.contDiffOn
    intro z hz
    have hp := e.symm.map_source hz
    have hi := (coverChart_source U hU q.proj.1 (e.symm z).proj).mp ((TangentBundle.mem_chart_source_iff _ _).mp hp)
    have hze := congrArg Prod.fst (he _ hp)
    rw [e.right_inv hz] at hze
    change z.1 ∈ U q.proj.1
    rw [hze,← hi]
    exact (e.symm z).proj.2.property
  have hw (p : TangentBundle I (Cover U)) (hp : p ∈ e.source) : e (f p) = G (e p) := by
    have hi := (coverChart_source U hU q.proj.1 p.proj).mp ((TangentBundle.mem_chart_source_iff _ _).mp hp)
    rw [he _ (hm hp),he _ hp]
    simp only [G,f,hi]; rfl
  apply (contMDiffOn_iff_of_subset_source (x := q) (y := q) (subset_refl e.source) hm).2
  refine ⟨?_,?_⟩
  · have hc : ContinuousOn (fun p => G (e p)) e.source := hG.continuousOn.comp e.continuousOn e.mapsTo
    refine (e.continuousOn_symm.comp hc (fun p hp => ?_)).congr (fun p hp => ?_)
    · rw [← hw p hp]; exact e.map_source (hm hp)
    · change f p = e.symm (G (e p))
      rw [← hw p hp,e.left_inv (hm hp)]
  · have hs : (extChartAt I.tangent q) '' e.source ⊆ (show Set (E × E) from e.target) := by
      rintro _ ⟨p,hp,rfl⟩
      exact e.map_source hp
    refine (hG.mono hs).congr ?_
    intro z hz
    have hzt := hs hz
    change (e (f (e.symm z)) : E × E) = G z
    exact (hw _ (e.symm.map_source hzt)).trans (congrArg G (e.right_inv hzt))
end

section
universe u
variable {n : ℕ} {S : Type u} [TopologicalSpace S] [ChartedSpace (F n) S] [IsManifold (𝓡 n) ∞ S]

theorem chart_der_bij (a : S) {z : F n} (hz : z ∈ (chartAt (F n) a).target) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) ((chartAt (F n) a).symm : F n → S) z) := by
  exact (mdifferentiable_chart (I := 𝓡 n) a).symm.mfderiv_bijective hz

theorem chart_nd {frm : TwoForm (F n) S} (hfrm : IsSymplectic frm) (a : S) {z : F n}
    (hz : z ∈ (chartAt (F n) a).target) : ND (formInChart frm a z) := by
  let y := (chartAt (F n) a).symm z
  let D : F n →L[ℝ] F n := mfderiv (𝓡 n) (𝓡 n) ((chartAt (F n) a).symm : F n → S) z
  let b : AF (F n) := frm y
  have hd : Function.Bijective D := chart_der_bij a hz
  intro v hv
  apply hd.1
  rw [map_zero]
  apply hfrm.2 y (D v)
  intro w
  change F n at w
  obtain ⟨j,rfl⟩ := hd.2 w
  exact (pull2 b D v j).symm.trans (hv j)

variable {ι : Type u} [Countable ι]
theorem assemble (frm : TwoForm (F n) S) (P : C n ≃L[ℝ] F n × F n)
    (U : ι → TopologicalSpace.Opens (C n)) (hU : ∀ i, Nonempty (U i)) (a : ι → S)
    (B : ι → C n → AF (C n)) (J : ι → C n → C n →L[ℝ] C n)
    (ht : ∀ (i : ι) (z : C n), z ∈ U i → fstP P z ∈ (chartAt (F n) (a i)).target)
    (hq : ∀ s : S, ∃ (i : ι) (z : C n), z ∈ U i ∧ (chartAt (F n) (a i)).symm (fstP P z) = s)
    (hb : ∀ i, ContDiffOn ℝ ∞ (B i) (U i) ∧ ∀ z ∈ U i, extDeriv (B i) z = 0)
    (hj : ∀ i, ContDiffOn ℝ ∞ (J i) (U i))
    (hGood : ∀ i z, z ∈ U i → Good (B i z) (J i z))
    (hB : ∀ i z v w, z ∈ U i → (P v).2 = 0 →
      B i z ![v,w] = formInChart frm (a i) (fstP P z) ![(P v).1,(P w).1]) : HasRealization frm := by
  let K := Cover U
  let cK := coverSpace U hU
  let hK := coverManifold U hU
  let e (i : ι) := chartAt (F n) (a i)
  let c (i : ι) := coverChart U hU i
  let pi : K → S := fun x => (e x.1).symm (fstP P x.2.val)
  let b : TwoForm (C n) K := fun x => B x.1 x.2.val
  have hloc (i : ι) {z : C n} (hz : z ∈ U i) : pi ((c i).symm z) = (e i).symm (fstP P z) := by
    change pi ((coverChart U hU i).symm z) = _
    rw [coverChart_symm U hU i hz]
  have hsub : Manifold.IsSubmersion (𝓘(ℝ,C n)) (𝓡 n) ∞ pi := by
    refine ⟨F n,inferInstance,inferInstance,?_⟩
    intro x
    have hm : (c x.1).source ⊆ pi ⁻¹' (e x.1).source := by
      intro y hy
      have hi := (coverChart_source U hU x.1 y).mp hy
      change (e y.1).symm (fstP P y.2.val) ∈ (e x.1).source
      rw [← hi]
      exact (e y.1).map_target (ht _ _ y.2.property)
    have hx : x ∈ (c x.1).source := (coverChart_source U hU _ _).2 rfl
    refine Manifold.IsSubmersionAtOfComplement.mk_of_charts P (c x.1) (e x.1) hx (hm hx)
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,C n)) (mem_range_self x.1))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) (n := ∞) (a x.1)) hm ?_
    intro z hz
    have hzu : z ∈ (U x.1 : Set (C n)) := by
      simpa only [OpenPartialHomeomorph.extend_target,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
        preimage_id,range_id,inter_univ,c,coverChart_target] using hz
    change e x.1 (pi ((c x.1).symm z)) = fstP P z
    rw [hloc _ hzu]
    exact (e x.1).right_inv (ht _ _ hzu)
  refine ⟨n,K,inferInstance,cK,hK,inferInstance,inferInstance,b,pi,?_,?_,?_,hsub,?_⟩
  · refine ⟨fun x => ?_,fun x v hv => ?_⟩
    · have he : EqOn (formInChart b x) (B x.1) (U x.1) := by
        intro z hz
        unfold formInChart
        change (b ((c x.1).symm z)).compContinuousLinearMap (mfderiv (𝓘(ℝ,C n)) (𝓘(ℝ,C n)) ((c x.1).symm : C n → K) z) = _
        have hId : mfderiv (𝓘(ℝ,C n)) (𝓘(ℝ,C n)) ((c x.1).symm : C n → K) z = ContinuousLinearMap.id ℝ (C n) := coverInvDeriv U hU _ hz
        rw [hId]
        change (B ((c x.1).symm z).1 ((c x.1).symm z).2.val).compContinuousLinearMap (ContinuousLinearMap.id ℝ (C n)) = _
        rw [show (c x.1).symm z = _ from coverChart_symm U hU _ hz]
        ext f; rfl
      change ContDiffOn ℝ ∞ (formInChart b x) (coverChart U hU x.1).target ∧ (∀ z ∈ (coverChart U hU x.1).target, extDeriv (formInChart b x) z = 0)
      simp only [coverChart_target]
      refine ⟨(hb x.1).1.congr he,fun z hz => ?_⟩
      have hf : formInChart b x =ᶠ[𝓝 z] B x.1 := Filter.mem_of_superset ((U x.1).2.mem_nhds hz) (fun _ hy => he hy)
      rw [hf.extDeriv_eq,(hb x.1).2 z hz]
    · by_contra hv'
      exact (ne_of_gt ((hGood x.1 x.2.val x.2.property).2.2 v hv')) (hv _)
  · right
    refine ⟨fun x => J x.1 x.2.val,coverSmoothEnd U hU J hj,?_⟩
    exact ⟨fun x => (hGood x.1 x.2.val x.2.property).1,
      fun x => (hGood x.1 x.2.val x.2.property).2.1,fun x => (hGood x.1 x.2.val x.2.property).2.2⟩
  · intro y
    obtain ⟨i,z,hz,he⟩ := hq y
    exact ⟨⟨i,⟨z,hz⟩⟩,he⟩
  · intro x w
    change F n at w
    let z : C n := x.2.val
    let D : F n →L[ℝ] F n := mfderiv (𝓡 n) (𝓡 n) ((e x.1).symm : F n → S) (fstP P z)
    have hz : z ∈ U x.1 := x.2.property
    have ht' := ht _ z hz
    have hx : (c x.1).symm z = x := by
      change (coverChart U hU x.1).symm z = x
      rw [coverChart_symm U hU _ hz]
    have hl : (pi ∘ ((c x.1).symm : C n → K)) =ᶠ[𝓝 z] (((e x.1).symm : F n → S) ∘ (fstP P : C n → F n)) :=
      Filter.mem_of_superset ((U x.1).2.mem_nhds hz) (fun _ hy => hloc _ hy)
    have hd : mfderiv (𝓘(ℝ,C n)) (𝓡 n) pi x = D.comp (fstP P) := by
      have hcz : z ∈ (chartAt (C n) x).symm.source := by
        change z ∈ (coverChart U hU x.1).target
        rw [coverChart_target]
        exact hz
      have h1 := mfderiv_comp (I := 𝓘(ℝ,C n)) (I' := 𝓘(ℝ,C n)) (I'' := 𝓡 n) z
        (f := ((c x.1).symm : C n → K)) (g := pi)
        (hx ▸ ((hsub.isSubmersionAt x).contMDiffAt.mdifferentiableAt (by simp)))
        ((mdifferentiable_chart (I := 𝓘(ℝ,C n)) x).symm.mdifferentiableAt hcz)
      have h2 := mfderiv_comp (I := 𝓘(ℝ,C n)) (I' := 𝓡 n) (I'' := 𝓡 n) z
        ((mdifferentiable_chart (I := 𝓡 n) (a x.1)).symm.mdifferentiableAt ht') (fstP P).mdifferentiableAt
      have h2' : mfderiv (𝓘(ℝ,C n)) (𝓡 n) (((e x.1).symm : F n → S) ∘ (fstP P : C n → F n)) z = D.comp (fstP P) := by
        have hm : mfderiv (𝓘(ℝ,C n)) (𝓡 n) (fstP P : C n → F n) z = fstP P := (fstP P).hasMFDerivAt.mfderiv
        change _ = D.comp _ at h2
        rw [hm] at h2
        exact h2
      have h1' : mfderiv (𝓘(ℝ,C n)) (𝓡 n) (pi ∘ ((c x.1).symm : C n → K)) z = mfderiv (𝓘(ℝ,C n)) (𝓡 n) pi x := by
        rw [coverInvDeriv U hU _ hz] at h1
        let Q : K → C n →L[ℝ] F n := fun y => mfderiv (𝓘(ℝ,C n)) (𝓡 n) pi y
        let R : C n →L[ℝ] F n := mfderiv (𝓘(ℝ,C n)) (𝓡 n) (pi ∘ ((c x.1).symm : C n → K)) z
        change R = Q x
        exact (show R = (Q ((c x.1).symm z)).comp (ContinuousLinearMap.id ℝ (C n)) from h1).trans
          ((ContinuousLinearMap.comp_id _).trans (congrArg Q hx))
      have h := hl.mfderiv_eq (I := 𝓘(ℝ,C n)) (I' := 𝓡 n)
      have h' : mfderiv (𝓘(ℝ,C n)) (𝓡 n) (pi ∘ ((c x.1).symm : C n → K)) z =
          mfderiv (𝓘(ℝ,C n)) (𝓡 n) (((e x.1).symm : F n → S) ∘ (fstP P : C n → F n)) z := by
        let Q : C n →L[ℝ] F n := mfderiv (𝓘(ℝ,C n)) (𝓡 n) (((e x.1).symm : F n → S) ∘ (fstP P : C n → F n)) z
        exact (show _ = (ContinuousLinearMap.id ℝ (F n)).comp Q from h).trans (ContinuousLinearMap.id_comp Q)
      exact h1'.symm.trans (h'.trans h2')
    obtain ⟨q,hq'⟩ := (chart_der_bij (a x.1) ht').2 w
    change F n at q
    change D q = w at hq'
    let v := P.symm (q,0)
    have hv : P v = (q,0) := P.apply_symm_apply _
    refine ⟨v,fun t => ?_,?_⟩
    · change C n at t
      let Q : C n →L[ℝ] F n := mfderiv (𝓘(ℝ,C n)) (𝓡 n) pi x
      let b' : AF (F n) := frm (pi x)
      change B x.1 z ![v,t] = b' ![w,Q t]
      calc
        _ = formInChart frm (a x.1) (fstP P z) ![(P v).1,(P t).1] := hB _ _ _ _ hz (congrArg Prod.snd hv)
        _ = _ := by
          rw [hv,show Q = D.comp (fstP P) from hd]
          exact (pull2 b' D q ((P t).1)).trans (congrArg (fun a => b' ![a,D ((P t).1)]) hq')
    · exact (DFunLike.congr_fun (show (mfderiv (𝓘(ℝ,C n)) (𝓡 n) pi x : C n →L[ℝ] F n) = D.comp (fstP P) from hd) v).trans
        ((congrArg (fun p : F n × F n => D p.1) hv).trans hq')
end
end OMAwork

open OMAwork

theorem OMA.solution : type_of% @OMA.S_mo_232623.main := by
  intro n S _ _ _ _ _ frm hfrm
  let P := complexProd n
  let A (x : S) := formInChart frm x
  let B (x : S) (z : C n) := splitForm P (A x (fstP P z)) (A x (chartAt (F n) x x))
  let V (x : S) : Set (C n) := fstP P ⁻¹' (chartAt (F n) x).target
  let z₀ (x : S) := P.symm (chartAt (F n) x x,0)
  have hz (x : S) : fstP P (z₀ x) = chartAt (F n) x x := by
    change (P (P.symm _)).1 = _; rw [P.apply_symm_apply]
  have hv (x : S) : z₀ x ∈ V x := by
    change fstP P (z₀ x) ∈ (chartAt (F n) x).target; rw [hz]; exact mem_chart_target _ _
  have ho (x : S) : IsOpen (V x) := (chartAt (F n) x).open_target.preimage (fstP P).continuous
  have hbc (x : S) := split_smooth_closed P (chartAt (F n) x).open_target (A x) (hfrm.1 x).1 (hfrm.1 x).2 (A x (chartAt (F n) x x))
  have hlocal (x : S) : ∃ (U : TopologicalSpace.Opens (C n)) (J : C n → C n →L[ℝ] C n),
      z₀ x ∈ U ∧ (U : Set (C n)) ⊆ V x ∧ ContDiffOn ℝ ∞ J U ∧ ∀ z ∈ U, Good (B x z) (J z) := by
    obtain ⟨J,hJ⟩ := const_compatible P (A x (chartAt (F n) x x)) (chart_nd hfrm x (mem_chart_target _ _))
    have hJ' : Good (B x (z₀ x)) J := by dsimp only [B]; rw [hz]; exact hJ
    obtain ⟨O,K,hO,hB,hK,hh⟩ := nearCompat hJ'
    let U : Set (C n) := V x ∩ B x ⁻¹' O
    have hU : IsOpen U := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      exact inter_mem ((ho x).mem_nhds hy.1) ((hbc x).1.continuousOn.continuousAt ((ho x).mem_nhds hy.1) (hO.mem_nhds hy.2))
    exact ⟨⟨U,hU⟩,K ∘ B x,⟨hv x,hB⟩,inter_subset_left,hK.comp ((hbc x).1.mono inter_subset_left) (fun y hy => hy.2),fun y hy => hh _ hy.2⟩
  choose U J hU hUV hJs hJg using hlocal
  let G (x : S) : Set S := (chartAt (F n) x).source ∩ (chartAt (F n) x) ⁻¹' ((fstP P) '' U x)
  have hg (x : S) : G x ∈ 𝓝 x := by
    have hOpen : IsOpenMap (fstP P : C n → F n) := isOpenMap_fst.comp P.toHomeomorph.isOpenMap
    have hi : chartAt (F n) x x ∈ fstP P '' (U x : Set (C n)) := ⟨z₀ x,hU x,hz x⟩
    exact inter_mem (chart_source_mem_nhds (F n) x) (((chartAt (F n) x).continuousAt (mem_chart_source _ _)) ((hOpen _ (U x).2).mem_nhds hi))
  obtain ⟨I,hI,hcover⟩ := TopologicalSpace.countable_cover_nhds hg
  let : Countable I := hI.to_subtype
  apply assemble frm P (fun i : I => U i) (fun i => ⟨⟨z₀ i,hU i⟩⟩) Subtype.val
    (fun i => B i) (fun i => J i)
  · exact fun i z h => hUV i h
  · intro y
    have h : y ∈ ⋃ x ∈ I, G x := by rw [hcover]; trivial
    simp only [mem_iUnion] at h
    obtain ⟨i,hi,hy,hz'⟩ := h
    obtain ⟨z,hz₁,hz₂⟩ := hz'
    exact ⟨⟨i,hi⟩,z,hz₁,by rw [hz₂]; exact (chartAt (F n) i).left_inv hy⟩
  · exact fun i => ⟨(hbc i).1.mono (hUV i), fun z h => (hbc i).2 z (hUV i h)⟩
  · exact fun i => hJs i
  · exact fun i => hJg i
  · intro i z v w _ h
    simp [B,A,h]