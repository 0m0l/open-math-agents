import OMAStatements.S_mo_468903

open OMA.S_mo_468903
open scoped Topology Manifold ContDiff

namespace OMA.P_mo_468903

noncomputable section

private lemma coe_C_eq_iff (x y : ℝ) : (x : C) = (y : C) ↔ ∃ m : ℤ, x - y = m := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hm ⊢
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith

private lemma coe_C_add_int (x : ℝ) (m : ℤ) : ((x + m : ℝ) : C) = (x : C) := by
  rw [coe_C_eq_iff]
  exact ⟨m, by ring⟩

private lemma rot_coe (x : ℝ) : rot (x : C) = phase x := by
  unfold rot phase
  rw [AddCircle.toCircle_apply_mk]
  simp [Circle.coe_exp]

private lemma rot_add (a b : C) : rot (a + b) = rot a * rot b := by
  simp [rot, AddCircle.toCircle_add]

private lemma rot_zero : rot 0 = 1 := by
  simp [rot]

private lemma rot_mul_star (a : C) : rot a * star (rot a) = 1 := by
  obtain ⟨r, rfl⟩ := circleSurj a
  rw [rot_coe]
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  simp

private lemma rot_mul_neg (a : C) : rot a * rot (-a) = 1 := by
  rw [← rot_add, add_neg_cancel, rot_zero]

private lemma tproj_eq_iff (z w : ℂ) :
    tproj z = tproj w ↔ ∃ m n : ℤ, z - w = ccoord (m : ℝ) (n : ℝ) := by
  unfold tproj ccoord
  simp only [Prod.mk.injEq, coe_C_eq_iff, Complex.ext_iff, Complex.sub_re, Complex.sub_im]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, hm, hn⟩
  · rintro ⟨m, n, hm, hn⟩
    exact ⟨⟨m, hm⟩, ⟨n, hn⟩⟩

private lemma gproj_eq_iff (p q : E) :
    gproj p = gproj q ↔ (∃ m n : ℤ, p.1.1 - q.1.1 = m ∧ p.1.2 - q.1.2 = n) ∧ p.2 = q.2 := by
  unfold gproj
  simp only [Motion.mk.injEq, coe_C_eq_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩, hv⟩
    exact ⟨⟨m, n, hm, hn⟩, hv⟩
  · rintro ⟨⟨m, n, hm, hn⟩, hv⟩
    exact ⟨⟨m, hm⟩, ⟨n, hn⟩, hv⟩

private lemma eventually_eq_const_of_int {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x₀ : X}
    (hf : ContinuousAt f x₀) (hint : ∀ᶠ x in 𝓝 x₀, ∃ m : ℤ, f x = m) :
    ∀ᶠ x in 𝓝 x₀, f x = f x₀ := by
  obtain ⟨m₀, hm₀⟩ := hint.self_of_nhds
  have hlt : ∀ᶠ x in 𝓝 x₀, dist (f x) (f x₀) < 1 :=
    hf.eventually (Metric.ball_mem_nhds (f x₀) zero_lt_one)
  filter_upwards [hint, hlt] with x ⟨m, hm⟩ hdist
  rw [Real.dist_eq, hm, hm₀] at hdist
  have hdiff : |(m - m₀ : ℤ)| < 1 := by
    exact_mod_cast (by simpa [Int.cast_sub] using hdist : |(m : ℝ) - (m₀ : ℝ)| < 1)
  have hdiff' := abs_lt.mp hdiff
  have heq : m = m₀ := by omega
  rw [hm, hm₀, heq]

private lemma torus_trans_eventually_add {e e' : OpenPartialHomeomorph Torus ℂ}
    (he : e ∈ atlas ℂ Torus) (he' : e' ∈ atlas ℂ Torus)
    {z₀ : ℂ} (hz₀ : z₀ ∈ (e.symm.trans e').source) :
    ∀ᶠ z in 𝓝 z₀, (e.symm.trans e' : ℂ → ℂ) z = z + ((e.symm.trans e' : ℂ → ℂ) z₀ - z₀) := by
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := he'
  have hsrc : ((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)).source ∈ 𝓝 z₀ :=
    ((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)).open_source.mem_nhds hz₀
  have hcont : ContinuousAt (fun z ↦ ((torusLocal.localInverseAt x).symm.trans
      (torusLocal.localInverseAt y)) z - z) z₀ :=
    (((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)).continuousOn.continuousAt
      hsrc).sub continuousAt_id
  have hint : ∀ᶠ z in 𝓝 z₀,
      ∃ m n : ℤ, ((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)) z - z =
        ccoord (m : ℝ) (n : ℝ) := by
    filter_upwards [hsrc] with z hz
    have hmem : tproj z ∈ (torusLocal.localInverseAt y).source := by
      have h1 : (torusLocal.localInverseAt x).symm z ∈ (torusLocal.localInverseAt y).source := hz.2
      rw [torusLocal.localInverseAt_symm] at h1
      exact h1
    have ht : tproj (((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)) z) =
        tproj z := by
      change tproj (torusLocal.localInverseAt y ((torusLocal.localInverseAt x).symm z)) = tproj z
      rw [torusLocal.localInverseAt_symm]
      exact torusLocal.apply_localInverseAt_of_mem hmem
    exact (tproj_eq_iff _ _).mp ht
  have hre : ∀ᶠ z in 𝓝 z₀,
      (((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)) z - z).re =
      (((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)) z₀ - z₀).re := by
    refine eventually_eq_const_of_int (Complex.continuous_re.continuousAt.comp hcont) ?_
    filter_upwards [hint] with z ⟨m, n, hmn⟩
    exact ⟨m, by rw [hmn]; rfl⟩
  have him : ∀ᶠ z in 𝓝 z₀,
      (((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)) z - z).im =
      (((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)) z₀ - z₀).im := by
    refine eventually_eq_const_of_int (Complex.continuous_im.continuousAt.comp hcont) ?_
    filter_upwards [hint] with z ⟨m, n, hmn⟩
    exact ⟨n, by rw [hmn]; rfl⟩
  filter_upwards [hre, him] with z hzre hzim
  have hsub : ((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)) z - z =
      ((torusLocal.localInverseAt x).symm.trans (torusLocal.localInverseAt y)) z₀ - z₀ :=
    Complex.ext hzre hzim
  exact eq_add_of_sub_eq' hsub

private lemma torus_isManifold : IsManifold 𝓘(ℂ, ℂ) ∞ Torus := by
  haveI : HasGroupoid Torus (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)) := by
    refine hasGroupoid_of_pregroupoid (M := Torus) (contDiffPregroupoid ∞ 𝓘(ℂ, ℂ)) ?_
    intro e e' he he' z₀ hz₀
    have hev := torus_trans_eventually_add he he' hz₀.1
    have hcd : ContDiffAt ℂ ∞ (fun z : ℂ ↦ z + ((e.symm.trans e' : ℂ → ℂ) z₀ - z₀)) z₀ :=
      contDiffAt_id.add contDiffAt_const
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  exact IsManifold.mk' 𝓘(ℂ, ℂ) ∞ Torus

private lemma torus_fderiv_trans (e e' : OpenPartialHomeomorph Torus ℂ)
    (he : e ∈ atlas ℂ Torus) (he' : e' ∈ atlas ℂ Torus)
    (z : ℂ) (hz : z ∈ (e.symm.trans e').source) :
    fderiv ℝ (e.symm.trans e' : ℂ → ℂ) z = ContinuousLinearMap.id ℝ ℂ := by
  have hev : (e.symm.trans e' : ℂ → ℂ) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ w + ((e.symm.trans e' : ℂ → ℂ) z - z)) :=
    torus_trans_eventually_add he he' hz
  rw [hev.fderiv_eq]
  exact ((hasFDerivAt_id (𝕜 := ℝ) z).add_const ((e.symm.trans e' : ℂ → ℂ) z - z)).fderiv

private lemma motion_trans_eventually_add {e e' : OpenPartialHomeomorph Motion E}
    (he : e ∈ atlas E Motion) (he' : e' ∈ atlas E Motion)
    {p₀ : E} (hp₀ : p₀ ∈ (e.symm.trans e').source) :
    ∀ᶠ p in 𝓝 p₀, (e.symm.trans e' : E → E) p =
      ((p.1.1 + (((e.symm.trans e' : E → E) p₀).1.1 - p₀.1.1),
        p.1.2 + (((e.symm.trans e' : E → E) p₀).1.2 - p₀.1.2)), p.2) := by
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := he'
  have hsrc : ((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)).source ∈ 𝓝 p₀ :=
    ((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)).open_source.mem_nhds hp₀
  have hcont : ContinuousAt ((motionLocal.localInverseAt x).symm.trans
      (motionLocal.localInverseAt y)) p₀ :=
    ((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)).continuousOn.continuousAt hsrc
  have hgp : ∀ᶠ p in 𝓝 p₀,
      (∃ m n : ℤ,
        (((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)) p).1.1 - p.1.1 = m ∧
        (((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)) p).1.2 - p.1.2 = n) ∧
      (((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)) p).2 = p.2 := by
    filter_upwards [hsrc] with p hp
    have hmem : gproj p ∈ (motionLocal.localInverseAt y).source := by
      have h1 : (motionLocal.localInverseAt x).symm p ∈ (motionLocal.localInverseAt y).source := hp.2
      rw [motionLocal.localInverseAt_symm] at h1
      exact h1
    have hg : gproj (((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)) p) =
        gproj p := by
      change gproj (motionLocal.localInverseAt y ((motionLocal.localInverseAt x).symm p)) = gproj p
      rw [motionLocal.localInverseAt_symm]
      exact motionLocal.apply_localInverseAt_of_mem hmem
    exact (gproj_eq_iff _ _).mp hg
  have h1 : ∀ᶠ p in 𝓝 p₀,
      (((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)) p).1.1 - p.1.1 =
      (((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)) p₀).1.1 - p₀.1.1 := by
    refine eventually_eq_const_of_int
      ((continuous_fst.comp continuous_fst).continuousAt.comp hcont |>.sub
        (continuous_fst.comp continuous_fst).continuousAt) ?_
    filter_upwards [hgp] with p ⟨⟨m, _, hm, _⟩, _⟩
    exact ⟨m, hm⟩
  have h2 : ∀ᶠ p in 𝓝 p₀,
      (((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)) p).1.2 - p.1.2 =
      (((motionLocal.localInverseAt x).symm.trans (motionLocal.localInverseAt y)) p₀).1.2 - p₀.1.2 := by
    refine eventually_eq_const_of_int
      ((continuous_snd.comp continuous_fst).continuousAt.comp hcont |>.sub
        (continuous_snd.comp continuous_fst).continuousAt) ?_
    filter_upwards [hgp] with p ⟨⟨_, n, _, hn⟩, _⟩
    exact ⟨n, hn⟩
  filter_upwards [h1, h2, hgp] with p hp1 hp2 ⟨_, hpv⟩
  ext
  · exact eq_add_of_sub_eq' hp1
  · exact eq_add_of_sub_eq' hp2
  · exact hpv

private lemma motion_isManifold : IsManifold 𝓘(ℝ, E) ∞ Motion := by
  haveI : HasGroupoid Motion (contDiffGroupoid ∞ 𝓘(ℝ, E)) := by
    refine hasGroupoid_of_pregroupoid (M := Motion) (contDiffPregroupoid ∞ 𝓘(ℝ, E)) ?_
    intro e e' he he' p₀ hp₀
    have hev := motion_trans_eventually_add he he' hp₀.1
    have hcd : ContDiffAt ℝ ∞ (fun p : E ↦
        ((p.1.1 + (((e.symm.trans e' : E → E) p₀).1.1 - p₀.1.1),
          p.1.2 + (((e.symm.trans e' : E → E) p₀).1.2 - p₀.1.2)), p.2)) p₀ := by
      fun_prop
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  exact IsManifold.mk' 𝓘(ℝ, E) ∞ Motion

private lemma contDiff_phase : ContDiff ℝ ∞ phase := by
  unfold phase
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

private lemma contDiff_liftMul : ContDiff ℝ ∞ liftMul := by
  unfold liftMul
  refine ContDiff.prodMk (ContDiff.prodMk ?_ ?_) ?_
  · exact ((contDiff_fst.comp contDiff_fst).comp contDiff_fst).add
      ((contDiff_fst.comp contDiff_fst).comp contDiff_snd)
  · exact ((contDiff_snd.comp contDiff_fst).comp contDiff_fst).add
      ((contDiff_snd.comp contDiff_fst).comp contDiff_snd)
  · exact (contDiff_snd.comp contDiff_fst).add
      ((contDiff_phase.comp ((contDiff_fst.comp contDiff_fst).comp contDiff_fst)).mul
        (contDiff_snd.comp contDiff_snd))

private lemma contDiff_liftInv : ContDiff ℝ ∞ liftInv := by
  unfold liftInv
  refine ContDiff.prodMk (ContDiff.prodMk ?_ ?_) ?_
  · exact (contDiff_fst.comp contDiff_fst).neg
  · exact (contDiff_snd.comp contDiff_fst).neg
  · exact ((contDiff_phase.comp (contDiff_fst.comp contDiff_fst).neg).mul contDiff_snd).neg

private lemma ccoord_eq (x y : ℝ) : ccoord x y = Complex.equivRealProdCLM.symm (x, y) := by
  apply Complex.ext <;> simp [ccoord]

private lemma contDiff_liftAct : ContDiff ℝ ∞ liftAct := by
  have hfun : liftAct = fun p : E × ℂ ↦
      Complex.equivRealProdCLM.symm
        (p.1.1.1 + p.2.re,
         p.1.1.2 + p.2.im + (p.1.2 * Complex.conjCLE (phase (p.1.1.1 + p.2.re))).re) := by
    funext p
    exact ccoord_eq _ _
  rw [hfun]
  refine Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk ?_ ?_)
  · exact ((contDiff_fst.comp contDiff_fst).comp contDiff_fst).add
      (Complex.reCLM.contDiff.comp contDiff_snd)
  · refine (((contDiff_snd.comp contDiff_fst).comp contDiff_fst).add
      (Complex.imCLM.contDiff.comp contDiff_snd)).add ?_
    refine Complex.reCLM.contDiff.comp
      (f := fun p : E × ℂ ↦ p.1.2 * Complex.conjCLE (phase (p.1.1.1 + p.2.re))) ?_
    refine (contDiff_snd.comp contDiff_fst).mul ?_
    refine Complex.conjCLE.contDiff.comp (contDiff_phase.comp ?_)
    exact ((contDiff_fst.comp contDiff_fst).comp contDiff_fst).add
      (Complex.reCLM.contDiff.comp contDiff_snd)

private lemma gproj_liftMul (p q : E) : gproj (liftMul (p, q)) = gproj p * gproj q := by
  change Motion.mk ((p.1.1 + q.1.1 : ℝ) : C) ((p.1.2 + q.1.2 : ℝ) : C)
      (p.2 + phase p.1.1 * q.2) =
    Motion.mk ((p.1.1 : C) + (q.1.1 : C)) ((p.1.2 : C) + (q.1.2 : C))
      (p.2 + rot (p.1.1 : C) * q.2)
  rw [rot_coe]
  rfl

private lemma gproj_liftInv (p : E) : gproj (liftInv p) = (gproj p)⁻¹ := by
  change Motion.mk ((-p.1.1 : ℝ) : C) ((-p.1.2 : ℝ) : C) (-(phase (-p.1.1) * p.2)) =
    Motion.mk (-(p.1.1 : C)) (-(p.1.2 : C)) (-(rot (-(p.1.1 : C)) * p.2))
  have hneg : (-(p.1.1 : C)) = ((-p.1.1 : ℝ) : C) := rfl
  rw [hneg, rot_coe]
  rfl

private lemma tproj_liftAct (p : E) (z : ℂ) : tproj (liftAct (p, z)) = act (gproj p) (tproj z) := by
  change (((p.1.1 + z.re : ℝ) : C),
      ((p.1.2 + z.im + (p.2 * star (phase (p.1.1 + z.re))).re : ℝ) : C)) =
    ((p.1.1 : C) + (z.re : C),
      (p.1.2 : C) + (z.im : C) + ((p.2 * star (rot ((p.1.1 : C) + (z.re : C)))).re : C))
  have hadd : (p.1.1 : C) + (z.re : C) = ((p.1.1 + z.re : ℝ) : C) := rfl
  rw [hadd, rot_coe]
  ext <;> simp [QuotientAddGroup.mk_add]

private lemma contMDiff_motion_mul :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : Motion × Motion ↦ p.1 * p.2) := by
  intro ⟨g, h⟩
  rw [contMDiffAt_iff]
  have hcsg := mem_chart_source E g
  have hcsh := mem_chart_source E h
  have hcont : ContinuousAt (fun p : Motion × Motion ↦ p.1 * p.2) (g, h) := by
    have hev : (fun p : Motion × Motion ↦ p.1 * p.2) =ᶠ[𝓝 (g, h)]
        fun p ↦ gproj (liftMul (chartAt E g p.1, chartAt E h p.2)) := by
      have hmem : (chartAt E g).source ×ˢ (chartAt E h).source ∈ 𝓝 (g, h) :=
        prod_mem_nhds ((chartAt E g).open_source.mem_nhds hcsg)
          ((chartAt E h).open_source.mem_nhds hcsh)
      filter_upwards [hmem] with ⟨g', h'⟩ ⟨hg', hh'⟩
      dsimp only
      rw [gproj_liftMul]
      have h1 : gproj (chartAt E g g') = g' := motionLocal.apply_localInverseAt_of_mem hg'
      have h2 : gproj (chartAt E h h') = h' := motionLocal.apply_localInverseAt_of_mem hh'
      rw [h1, h2]
    exact ((motionLocal.continuous.comp contDiff_liftMul.continuous).continuousAt.comp
      (((chartAt E g).continuousAt hcsg).prodMap ((chartAt E h).continuousAt hcsh))).congr hev.symm
  refine ⟨hcont, ?_⟩
  let u₀ : E × E := (chartAt E g g, chartAt E h h)
  let y₀ : E := Classical.choose (motionSurj (g * h))
  have hy₀ : gproj y₀ = g * h := Classical.choose_spec (motionSurj (g * h))
  have hu₀ : gproj (liftMul u₀) = gproj y₀ := by
    rw [gproj_liftMul, hy₀]
    have h1 : gproj (chartAt E g g) = g := motionLocal.apply_localInverseAt_of_mem hcsg
    have h2 : gproj (chartAt E h h) = h := motionLocal.apply_localInverseAt_of_mem hcsh
    rw [h1, h2]
  obtain ⟨⟨m, n, hm, hn⟩, hv⟩ := (gproj_eq_iff _ _).mp hu₀
  let shift : E → E := fun p ↦ ((p.1.1 - m, p.1.2 - n), p.2)
  have hshift_proj : ∀ p : E, gproj (shift p) = gproj p := by
    intro p
    rw [gproj_eq_iff]
    exact ⟨⟨-m, -n, by simp [shift], by simp [shift]⟩, rfl⟩
  have hshift_u₀ : shift (liftMul u₀) = y₀ := by
    ext
    · simp only [shift]; linarith
    · simp only [shift]; linarith
    · exact hv
  have htgt : (chartAt E (g * h)).target ∈ 𝓝 y₀ :=
    (chartAt E (g * h)).open_target.mem_nhds motionLocal.self_mem_localInverseAt_target
  have hshift_cont : Continuous shift := by fun_prop
  have hev : (extChartAt 𝓘(ℝ, E) (g * h) ∘ (fun p : Motion × Motion ↦ p.1 * p.2) ∘
      (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (g, h)).symm) =ᶠ[𝓝 u₀] (shift ∘ liftMul) := by
    have hmem : ∀ᶠ u in 𝓝 u₀, shift (liftMul u) ∈ (chartAt E (g * h)).target :=
      (hshift_cont.comp contDiff_liftMul.continuous).continuousAt.eventually
        (by rw [Function.comp_apply, hshift_u₀]; exact htgt)
    filter_upwards [hmem] with u hu
    change (chartAt E (g * h)) (((chartAt E g).symm u.1) * ((chartAt E h).symm u.2)) =
      shift (liftMul u)
    have h1 : (chartAt E g).symm u.1 = gproj u.1 := congrFun (motionLocal.localInverseAt_symm _) u.1
    have h2 : (chartAt E h).symm u.2 = gproj u.2 := congrFun (motionLocal.localInverseAt_symm _) u.2
    rw [h1, h2, ← gproj_liftMul, ← hshift_proj (liftMul u)]
    have h3 : gproj (shift (liftMul u)) = (chartAt E (g * h)).symm (shift (liftMul u)) :=
      (congrFun (motionLocal.localInverseAt_symm _) _).symm
    rw [h3]
    exact (chartAt E (g * h)).right_inv hu
  have hcd : ContDiffAt ℝ ∞ (shift ∘ liftMul) u₀ := by
    have hs : ContDiff ℝ ∞ shift := by
      unfold shift
      fun_prop
    exact (hs.comp contDiff_liftMul).contDiffAt
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma contMDiff_motion_inv :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun g : Motion ↦ g⁻¹) := by
  intro g
  rw [contMDiffAt_iff]
  have hcsg := mem_chart_source E g
  have hcont : ContinuousAt (fun g : Motion ↦ g⁻¹) g := by
    have hev : (fun g : Motion ↦ g⁻¹) =ᶠ[𝓝 g] fun g' ↦ gproj (liftInv (chartAt E g g')) := by
      filter_upwards [(chartAt E g).open_source.mem_nhds hcsg] with g' hg'
      rw [gproj_liftInv]
      have h1 : gproj (chartAt E g g') = g' := motionLocal.apply_localInverseAt_of_mem hg'
      rw [h1]
    exact ((motionLocal.continuous.comp contDiff_liftInv.continuous).continuousAt.comp
      ((chartAt E g).continuousAt hcsg)).congr hev.symm
  refine ⟨hcont, ?_⟩
  let u₀ : E := chartAt E g g
  let y₀ : E := Classical.choose (motionSurj g⁻¹)
  have hy₀ : gproj y₀ = g⁻¹ := Classical.choose_spec (motionSurj g⁻¹)
  have hu₀ : gproj (liftInv u₀) = gproj y₀ := by
    rw [gproj_liftInv, hy₀]
    have h1 : gproj (chartAt E g g) = g := motionLocal.apply_localInverseAt_of_mem hcsg
    rw [h1]
  obtain ⟨⟨m, n, hm, hn⟩, hv⟩ := (gproj_eq_iff _ _).mp hu₀
  let shift : E → E := fun p ↦ ((p.1.1 - m, p.1.2 - n), p.2)
  have hshift_proj : ∀ p : E, gproj (shift p) = gproj p := by
    intro p
    rw [gproj_eq_iff]
    exact ⟨⟨-m, -n, by simp [shift], by simp [shift]⟩, rfl⟩
  have hshift_u₀ : shift (liftInv u₀) = y₀ := by
    ext
    · simp only [shift]; linarith
    · simp only [shift]; linarith
    · exact hv
  have htgt : (chartAt E g⁻¹).target ∈ 𝓝 y₀ :=
    (chartAt E g⁻¹).open_target.mem_nhds motionLocal.self_mem_localInverseAt_target
  have hshift_cont : Continuous shift := by fun_prop
  have hev : (extChartAt 𝓘(ℝ, E) g⁻¹ ∘ (fun g : Motion ↦ g⁻¹) ∘
      (extChartAt 𝓘(ℝ, E) g).symm) =ᶠ[𝓝 u₀] (shift ∘ liftInv) := by
    have hmem : ∀ᶠ u in 𝓝 u₀, shift (liftInv u) ∈ (chartAt E g⁻¹).target :=
      (hshift_cont.comp contDiff_liftInv.continuous).continuousAt.eventually
        (by rw [Function.comp_apply, hshift_u₀]; exact htgt)
    filter_upwards [hmem] with u hu
    change (chartAt E g⁻¹) (((chartAt E g).symm u)⁻¹) = shift (liftInv u)
    have h1 : (chartAt E g).symm u = gproj u := congrFun (motionLocal.localInverseAt_symm _) u
    rw [h1, ← gproj_liftInv, ← hshift_proj (liftInv u)]
    have h3 : gproj (shift (liftInv u)) = (chartAt E g⁻¹).symm (shift (liftInv u)) :=
      (congrFun (motionLocal.localInverseAt_symm _) _).symm
    rw [h3]
    exact (chartAt E g⁻¹).right_inv hu
  have hcd : ContDiffAt ℝ ∞ (shift ∘ liftInv) u₀ := by
    have hs : ContDiff ℝ ∞ shift := by
      unfold shift
      fun_prop
    exact (hs.comp contDiff_liftInv).contDiffAt
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma motion_lieGroup : LieGroup 𝓘(ℝ, E) ∞ Motion := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ Motion := motion_isManifold
  haveI : ContMDiffMul 𝓘(ℝ, E) ∞ Motion := ⟨contMDiff_motion_mul⟩
  exact ⟨contMDiff_motion_inv⟩

private lemma contMDiff_act :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : Motion × Torus ↦ act p.1 p.2) := by
  intro ⟨g, p⟩
  rw [contMDiffAt_iff]
  have hcsg := mem_chart_source E g
  have hcsp := mem_chart_source ℂ p
  have hcont : ContinuousAt (fun q : Motion × Torus ↦ act q.1 q.2) (g, p) := by
    have hev : (fun q : Motion × Torus ↦ act q.1 q.2) =ᶠ[𝓝 (g, p)]
        fun q ↦ tproj (liftAct (chartAt E g q.1, chartAt ℂ p q.2)) := by
      have hmem : (chartAt E g).source ×ˢ (chartAt ℂ p).source ∈ 𝓝 (g, p) :=
        prod_mem_nhds ((chartAt E g).open_source.mem_nhds hcsg)
          ((chartAt ℂ p).open_source.mem_nhds hcsp)
      filter_upwards [hmem] with ⟨g', p'⟩ ⟨hg', hp'⟩
      dsimp only
      rw [tproj_liftAct]
      have h1 : gproj (chartAt E g g') = g' := motionLocal.apply_localInverseAt_of_mem hg'
      have h2 : tproj (chartAt ℂ p p') = p' := torusLocal.apply_localInverseAt_of_mem hp'
      rw [h1, h2]
    exact ((torusLocal.continuous.comp contDiff_liftAct.continuous).continuousAt.comp
      (((chartAt E g).continuousAt hcsg).prodMap ((chartAt ℂ p).continuousAt hcsp))).congr hev.symm
  refine ⟨hcont, ?_⟩
  let u₀ : E × ℂ := (chartAt E g g, chartAt ℂ p p)
  let y₀ : ℂ := Classical.choose (torusSurj (act g p))
  have hy₀ : tproj y₀ = act g p := Classical.choose_spec (torusSurj (act g p))
  have hu₀ : tproj (liftAct u₀) = tproj y₀ := by
    rw [tproj_liftAct, hy₀]
    have h1 : gproj (chartAt E g g) = g := motionLocal.apply_localInverseAt_of_mem hcsg
    have h2 : tproj (chartAt ℂ p p) = p := torusLocal.apply_localInverseAt_of_mem hcsp
    rw [h1, h2]
  obtain ⟨m, n, hmn⟩ := (tproj_eq_iff _ _).mp hu₀
  let shift : ℂ → ℂ := fun z ↦ z - ccoord (m : ℝ) (n : ℝ)
  have hshift_proj : ∀ z : ℂ, tproj (shift z) = tproj z := by
    intro z
    rw [tproj_eq_iff]
    refine ⟨-m, -n, ?_⟩
    apply Complex.ext <;> simp [shift, ccoord]
  have hshift_u₀ : shift (liftAct u₀) = y₀ := by
    simp only [shift]
    rw [← hmn]
    ring
  have htgt : (chartAt ℂ (act g p)).target ∈ 𝓝 y₀ :=
    (chartAt ℂ (act g p)).open_target.mem_nhds torusLocal.self_mem_localInverseAt_target
  have hshift_cont : Continuous shift := by fun_prop
  have hev : (extChartAt 𝓘(ℝ, ℂ) (act g p) ∘ (fun q : Motion × Torus ↦ act q.1 q.2) ∘
      (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) (g, p)).symm) =ᶠ[𝓝 u₀] (shift ∘ liftAct) := by
    have hmem : ∀ᶠ u in 𝓝 u₀, shift (liftAct u) ∈ (chartAt ℂ (act g p)).target :=
      (hshift_cont.comp contDiff_liftAct.continuous).continuousAt.eventually
        (by rw [Function.comp_apply, hshift_u₀]; exact htgt)
    filter_upwards [hmem] with u hu
    change (chartAt ℂ (act g p)) (act ((chartAt E g).symm u.1) ((chartAt ℂ p).symm u.2)) =
      shift (liftAct u)
    have h1 : (chartAt E g).symm u.1 = gproj u.1 := congrFun (motionLocal.localInverseAt_symm _) u.1
    have h2 : (chartAt ℂ p).symm u.2 = tproj u.2 := congrFun (torusLocal.localInverseAt_symm _) u.2
    rw [h1, h2, ← tproj_liftAct, ← hshift_proj (liftAct u)]
    have h3 : tproj (shift (liftAct u)) = (chartAt ℂ (act g p)).symm (shift (liftAct u)) :=
      (congrFun (torusLocal.localInverseAt_symm _) _).symm
    rw [h3]
    exact (chartAt ℂ (act g p)).right_inv hu
  have hcd : ContDiffAt ℝ ∞ (shift ∘ liftAct) u₀ := by
    have hs : ContDiff ℝ ∞ shift := contDiff_id.sub contDiff_const
    exact (hs.comp contDiff_liftAct).contDiffAt
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma translation_mul (v w : ℂ) :
    translation (v + w) = translation v * translation w := by
  change Motion.mk 0 0 (v + w) = Motion.mk (0 + 0) (0 + 0) (v + rot 0 * w)
  simp [rot_zero]

private lemma translation_inv (v : ℂ) : (translation v)⁻¹ = translation (-v) := by
  change Motion.mk (-0) (-0) (-(rot (-0) * v)) = Motion.mk 0 0 (-v)
  simp [rot_zero]

private lemma conj_translation (g : Motion) (v : ℂ) :
    g * translation v * g⁻¹ = translation (rot g.a * v) := by
  change Motion.mk (g.a + 0 + -g.a) (g.b + 0 + -g.b)
      (g.v + rot g.a * v + rot (g.a + 0) * -(rot (-g.a) * g.v)) =
    Motion.mk 0 0 (rot g.a * v)
  congr 1
  · simp
  · simp
  · simp only [add_zero, mul_neg]
    have h : rot g.a * (rot (-g.a) * g.v) = g.v := by
      rw [← mul_assoc, rot_mul_neg, one_mul]
    rw [h]
    ring

private lemma comm_deriv_ne_zero :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      (extChartAt 𝓘(ℝ, E) (1 : Motion) (comm (rotation s) (translation (↑t : ℂ)))).2) 0) 0 ≠ 0 := by
  let x₀ : E := Classical.choose (motionSurj (1 : Motion))
  have hx₀ : gproj x₀ = 1 := Classical.choose_spec (motionSurj (1 : Motion))
  have hx₀a : (x₀.1.1 : C) = 0 := congrArg Motion.a hx₀
  have hx₀b : (x₀.1.2 : C) = 0 := congrArg Motion.b hx₀
  have hx₀v : x₀.2 = 0 := congrArg Motion.v hx₀
  have hgv : ∀ v : ℂ, gproj (x₀.1, v) = translation v := by
    intro v
    change Motion.mk (x₀.1.1 : C) (x₀.1.2 : C) v = Motion.mk 0 0 v
    rw [hx₀a, hx₀b]
  have htgt : (chartAt E (1 : Motion)).target ∈ 𝓝 x₀ :=
    (chartAt E (1 : Motion)).open_target.mem_nhds motionLocal.self_mem_localInverseAt_target
  have hev_v : ∀ᶠ v : ℂ in 𝓝 (0 : ℂ), (extChartAt 𝓘(ℝ, E) (1 : Motion) (translation v)).2 = v := by
    have hcont : Continuous (fun v : ℂ ↦ (x₀.1, v)) := continuous_const.prodMk continuous_id
    have h0 : (x₀.1, (0 : ℂ)) = x₀ := Prod.ext rfl hx₀v.symm
    have hmem : ∀ᶠ v : ℂ in 𝓝 (0 : ℂ), (x₀.1, v) ∈ (chartAt E (1 : Motion)).target :=
      hcont.continuousAt.eventually (by dsimp only; rw [h0]; exact htgt)
    filter_upwards [hmem] with v hv
    change ((chartAt E (1 : Motion)) (translation v)).2 = v
    rw [← hgv v]
    have h3 : gproj (x₀.1, v) = (chartAt E (1 : Motion)).symm (x₀.1, v) :=
      (congrFun (motionLocal.localInverseAt_symm _) _).symm
    rw [h3, (chartAt E (1 : Motion)).right_inv hv]
  have hcomm : ∀ s t : ℝ,
      comm (rotation s) (translation (↑t : ℂ)) = translation ((phase s - 1) * (↑t : ℂ)) := by
    intro s t
    unfold OMA.S_mo_468903.comm
    rw [conj_translation, translation_inv, ← translation_mul]
    have ha : rot (rotation s).a = phase s := rot_coe s
    rw [ha]
    congr 1
    ring
  have hinner : ∀ s : ℝ,
      deriv (fun t : ℝ ↦
        (extChartAt 𝓘(ℝ, E) (1 : Motion) (comm (rotation s) (translation (↑t : ℂ)))).2) 0 =
      phase s - 1 := by
    intro s
    have hcont : Continuous (fun t : ℝ ↦ (phase s - 1) * (↑t : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    have hev_t : (fun t : ℝ ↦
        (extChartAt 𝓘(ℝ, E) (1 : Motion) (comm (rotation s) (translation (↑t : ℂ)))).2) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ (phase s - 1) * (↑t : ℂ)) := by
      have h0 : (phase s - 1) * ((0 : ℝ) : ℂ) = 0 := by simp
      have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
          (extChartAt 𝓘(ℝ, E) (1 : Motion) (translation ((phase s - 1) * (↑t : ℂ)))).2 =
          (phase s - 1) * (↑t : ℂ) :=
        hcont.continuousAt.eventually (by dsimp only; rw [h0]; exact hev_v)
      filter_upwards [hmem] with t ht
      rw [hcomm s t]
      exact ht
    rw [hev_t.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ (phase s - 1) * (↑t : ℂ)) (phase s - 1) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (phase s - 1)
    exact hd.deriv
  simp_rw [hinner]
  have hd_phase : HasDerivAt (fun s : ℝ ↦ phase s - 1) ((↑(2 * Real.pi) : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (↑(2 * Real.pi * s) : ℂ) * Complex.I)
        ((↑(2 * Real.pi) : ℂ) * Complex.I) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
      simpa using hlin.ofReal_comp.mul_const Complex.I
    have hexp : HasDerivAt phase ((↑(2 * Real.pi) : ℂ) * Complex.I) 0 := by
      convert h1.cexp using 1
      · funext x
        unfold phase
        push_cast
        rfl
      · simp
    simpa using hexp.sub_const (1 : ℂ)
  rw [hd_phase.deriv]
  simp [Real.pi_ne_zero]

private lemma act_faithful (g : Motion) (hg : ∀ p : Torus, act g p = p) : g = 1 := by
  have ha : g.a = 0 := by
    have h0 := congrArg Prod.fst (hg (0, 0))
    simpa [act] using h0
  have hconst : ∀ t : ℝ, ((g.v * star (phase t)).re : C) = -g.b := by
    intro t
    have h := congrArg Prod.snd (hg ((t : C), 0))
    simp only [act, ha, zero_add, add_zero, rot_coe] at h
    exact eq_neg_of_add_eq_zero_right h
  let f : ℝ → ℝ := fun t ↦ (g.v * star (phase t)).re
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ ↦ g.v * Complex.conjCLE (phase t)) :=
      continuous_const.mul (Complex.conjCLE.continuous.comp contDiff_phase.continuous)
    exact Complex.continuous_re.comp h1
  have hf_loc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    have hev : ∀ᶠ t in 𝓝 t₀, f t - f t₀ = f t₀ - f t₀ := by
      refine eventually_eq_const_of_int (hf_cont.continuousAt.sub continuousAt_const) ?_
      filter_upwards with t
      have hsub : ((f t : ℝ) : C) = ((f t₀ : ℝ) : C) := by
        rw [hconst t, hconst t₀]
      exact (coe_C_eq_iff (f t) (f t₀)).mp hsub
    filter_upwards [hev] with t ht
    linarith
  have hf_eq : ∀ t : ℝ, f t = f 0 := fun t ↦
    hf_loc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ t) (Set.mem_univ 0)
  have h0 : f 0 = g.v.re := by simp [f, phase]
  have hhalf : f (1 / 2) = -g.v.re := by
    have hp : phase (1 / 2) = -1 := by
      unfold phase
      have : (2 * Real.pi * (1 / 2 : ℝ)) = Real.pi := by ring
      rw [this]
      exact Complex.exp_pi_mul_I
    dsimp only [f]
    rw [hp]
    simp
  have hquarter : f (1 / 4) = g.v.im := by
    have hp : phase (1 / 4) = Complex.I := by
      unfold phase
      have : (2 * Real.pi * (1 / 4 : ℝ)) = Real.pi / 2 := by ring
      rw [this]
      push_cast
      exact Complex.exp_pi_div_two_mul_I
    dsimp only [f]
    rw [hp]
    simp
  have hvre : g.v.re = 0 := by linarith [hf_eq (1 / 2), h0, hhalf]
  have hvim : g.v.im = 0 := by linarith [hf_eq (1 / 4), h0, hquarter]
  have hv : g.v = 0 := Complex.ext hvre hvim
  have hb : g.b = 0 := by
    have h := hconst 0
    simp [hv] at h
    exact h
  cases g
  simp only at ha hb hv
  subst ha hb hv
  rfl

end

end OMA.P_mo_468903

open OMA.P_mo_468903

theorem OMA.solution : type_of% @OMA.S_mo_468903.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- CompactSpace Torus
    haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    infer_instance
  · -- ConnectedSpace Torus
    infer_instance
  · -- IsManifold 𝓘(ℂ,ℂ) ∞ Torus
    exact torus_isManifold
  · -- tproj fiber characterization
    exact tproj_eq_iff
  · -- flatMetric = inner ℝ
    intro u v
    unfold flatMetric
    rw [Complex.inner]
    simp [mul_comm]
  · -- fderiv of Torus transition maps
    exact torus_fderiv_trans
  · -- flatMetric positive definite
    intro u hu
    unfold flatMetric
    have h : (star u * u).re = u.re ^ 2 + u.im ^ 2 := by
      simp [pow_two]
    rw [h]
    rcases (Complex.ext_iff.not.mp hu) with hne
    push_neg at hne
    by_cases hre : u.re = 0
    · have him : u.im ≠ 0 := hne hre
      positivity
    · positivity
  · -- flatMetric I-invariance and flatArea
    intro u v
    constructor
    · unfold flatMetric
      simp [mul_assoc, mul_left_comm, mul_comm]
      ring
    · unfold flatArea flatMetric
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      simp [Fin.sum_univ_two, Fin.removeNth]
      ring
  · -- extDeriv of constant flatArea is 0
    intro z
    unfold extDeriv
    rw [show (fun _ : ℂ ↦ flatArea) = Function.const ℂ flatArea from rfl, fderiv_const]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · -- LieGroup Motion
    exact motion_lieGroup
  · -- Injective translation
    intro v w h
    exact congrArg Motion.v h
  · -- IsConnected (Set.range translation)
    have hcont : Continuous translation :=
      motionLocal.continuous.comp (continuous_const.prodMk continuous_id)
    exact isConnected_range hcont
  · -- IsClosed (Set.range translation)
    have hrange : Set.range translation = {g : Motion | g.a = 0 ∧ g.b = 0} := by
      ext g
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨ha, hb⟩
        refine ⟨g.v, ?_⟩
        cases g
        simp only at ha hb
        subst ha hb
        rfl
    rw [hrange]
    have hcont : Continuous (fun g : Motion ↦ (g.a, g.b)) :=
      continuous_fst.comp motionHomeo.continuous
    have hpre : {g : Motion | g.a = 0 ∧ g.b = 0} = (fun g : Motion ↦ (g.a, g.b)) ⁻¹' {(0, 0)} := by
      ext g
      simp
    rw [hpre]
    exact isClosed_singleton.preimage hcont
  · -- translation homomorphism
    exact translation_mul
  · -- conjugation of translation
    exact conj_translation
  · -- commutator mixed derivative nonzero
    exact comm_deriv_ne_zero
  · -- act 1 p = p
    intro p
    change (0 + p.1, 0 + p.2 + (((0 : ℂ) * star (rot (0 + p.1))).re : C)) = p
    ext <;> simp
  · -- act (g * h) p = act g (act h p)
    intro g h p
    ext
    · exact add_assoc g.a h.a p.1
    · simp only [act]
      have hre : ((g.v + rot g.a * h.v) * star (rot (g.a + h.a + p.1))).re =
          (g.v * star (rot (g.a + (h.a + p.1)))).re + (h.v * star (rot (h.a + p.1))).re := by
        rw [add_assoc g.a h.a p.1, rot_add, star_mul', add_mul]
        have h1 : rot g.a * h.v * (star (rot g.a) * star (rot (h.a + p.1))) =
            h.v * star (rot (h.a + p.1)) := by
          calc rot g.a * h.v * (star (rot g.a) * star (rot (h.a + p.1)))
              = (rot g.a * star (rot g.a)) * (h.v * star (rot (h.a + p.1))) := by ring
            _ = 1 * (h.v * star (rot (h.a + p.1))) := by rw [rot_mul_star]
            _ = h.v * star (rot (h.a + p.1)) := one_mul _
        rw [h1]
        simp [mul_comm, mul_assoc, mul_left_comm]
      change g.b + h.b + p.2 + (((g.v + rot g.a * h.v) * star (rot (g.a + h.a + p.1))).re : C) =
        g.b + (h.b + p.2 + ((h.v * star (rot (h.a + p.1))).re : C)) +
          ((g.v * star (rot (g.a + (h.a + p.1)))).re : C)
      rw [hre, QuotientAddGroup.mk_add]
      abel
  · -- ContMDiff act
    exact contMDiff_act
  · -- faithful action
    exact act_faithful
  · -- transitive action
    intro p q
    refine ⟨⟨q.1 - p.1, q.2 - p.2, 0⟩, ?_⟩
    ext <;> simp [act]
