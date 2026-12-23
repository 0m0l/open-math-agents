import OMAStatements.S_mo_479909
import Mathlib

namespace OMA.P_mo_479909

open Set Function Filter Topology WithLp
open scoped Manifold ContDiff

noncomputable section

instance factOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The cylinder: a circle times the closed half-line. -/
abbrev Cyl := AddCircle (1 : ℝ) × Set.Ici (0 : ℝ)

/-- Swap the factors into the model half-space. -/
def swapH : ℝ × Set.Ici (0 : ℝ) ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨toLp 2 ![p.2.1, p.1], by simpa using (show (0:ℝ) ≤ p.2.1 from p.2.2)⟩
  invFun y := (y.1 1, ⟨y.1 0, y.2⟩)
  left_inv p := by
    rcases p with ⟨s, t, ht⟩
    simp
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    · exact Continuous.subtype_mk ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) _

/-- The chart with cut at `c`. -/
def chartC (c : ℝ) : OpenPartialHomeomorph Cyl (EuclideanHalfSpace 2) :=
  ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) c).symm.prod
    (OpenPartialHomeomorph.refl (Set.Ici (0 : ℝ)))).trans swapH.toOpenPartialHomeomorph

lemma chartC_symm_apply (c : ℝ) (y : EuclideanHalfSpace 2) :
    (chartC c).symm y = (((y.1 1 : ℝ) : AddCircle (1 : ℝ)), ⟨y.1 0, y.2⟩) := rfl

lemma chartC_apply_val (c : ℝ) (p : Cyl) :
    ((chartC c) p).1 = toLp 2 ![p.2.1, (AddCircle.equivIco (1 : ℝ) c p.1 : ℝ)] := rfl

lemma mem_chartC_source (c : ℝ) (p : Cyl) :
    p ∈ (chartC c).source ↔ p.1 ≠ ((c : ℝ) : AddCircle (1 : ℝ)) := by
  simp [chartC]

/-- The cut point opposite to `p`. -/
def cutOf (p : Cyl) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p.1 : ℝ) + 1 / 2

lemma mem_chart_cutOf (p : Cyl) : p ∈ (chartC (cutOf p)).source := by
  rw [mem_chartC_source]
  intro h
  set s : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p.1 : ℝ) with hs
  have hp : ((s : ℝ) : AddCircle (1 : ℝ)) = p.1 := AddCircle.coe_equivIco
  have h1 : s ∈ Ico s (s + 1) := ⟨le_rfl, by linarith⟩
  have h2 : s + 1 / 2 ∈ Ico s (s + 1) := ⟨by linarith, by linarith⟩
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp (hp.trans h)
  linarith

instance : ChartedSpace (EuclideanHalfSpace 2) Cyl where
  atlas := range chartC
  chartAt p := chartC (cutOf p)
  mem_chart_source p := mem_chart_cutOf p
  chart_mem_atlas p := mem_range_self _

lemma chartAt_eq (p : Cyl) : chartAt (EuclideanHalfSpace 2) p = chartC (cutOf p) := rfl

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma I2_symm_val {w : E2} (hw : w ∈ range (𝓡∂ 2)) : ((𝓡∂ 2).symm w).1 = w :=
  (𝓡∂ 2).right_inv hw

lemma equivIco_coe_val (c x : ℝ) :
    (AddCircle.equivIco (1 : ℝ) c (x : AddCircle (1 : ℝ)) : ℝ) = toIcoMod one_pos c x := rfl

lemma trans_eq (c c' : ℝ) {w : E2} (hw : w ∈ range (𝓡∂ 2)) :
    ((𝓡∂ 2) ∘ ((chartC c).symm ≫ₕ chartC c') ∘ (𝓡∂ 2).symm) w =
      toLp 2 ![w 0, toIcoMod one_pos c' (w 1)] := by
  have h := I2_symm_val hw
  change ((chartC c') ((chartC c).symm ((𝓡∂ 2).symm w))).1 = _
  rw [chartC_apply_val, chartC_symm_apply]
  simp only [h, equivIco_coe_val]

lemma transition_contDiffOn (c c' : ℝ) :
    ContDiffOn ℝ ⊤ ((𝓡∂ 2) ∘ ((chartC c).symm ≫ₕ chartC c') ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' ((chartC c).symm ≫ₕ chartC c').source ∩ range (𝓡∂ 2)) := by
  intro w ⟨hws, hwr⟩
  have hsrc : ((chartC c).symm ((𝓡∂ 2).symm w)) ∈ (chartC c').source := by
    rw [OpenPartialHomeomorph.trans_source] at hws
    exact hws.2
  rw [mem_chartC_source, chartC_symm_apply] at hsrc
  simp only at hsrc
  rw [I2_symm_val hwr] at hsrc
  have hmod : ¬ (w 1) ≡ c' [PMOD (1 : ℝ)] := by
    intro hm
    exact hsrc ((AddCommGroup.modEq_iff_eq_mod_zmultiples).mp hm)
  set k := toIcoDiv one_pos c' (w 1) with hk
  have hev : ∀ᶠ z in 𝓝 w, toIcoDiv one_pos c' (z 1) = k :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousAt.tendsto).eventually
      (eventuallyEq_toIcoDiv_nhds one_pos c' hmod)
  let A : E2 → E2 := fun z => z - ((k : ℝ)) • EuclideanSpace.single 1 1
  have hA : ContDiff ℝ ⊤ A := contDiff_id.sub contDiff_const
  have key : ∀ z ∈ range (𝓡∂ 2), toIcoDiv one_pos c' (z 1) = k →
      ((𝓡∂ 2) ∘ ((chartC c).symm ≫ₕ chartC c') ∘ (𝓡∂ 2).symm) z = A z := by
    intro z hz hkz
    rw [trans_eq c c' hz]
    ext i
    fin_cases i <;> simp [A, toIcoMod, hkz, zsmul_eq_mul]
  refine (hA.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ (key w hwr rfl)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z hz hzs
  exact key z hzs.2 hz

instance isManifoldCyl : IsManifold (𝓡∂ 2) ⊤ Cyl :=
  isManifold_of_contDiffOn (𝓡∂ 2) ⊤ Cyl (fun e e' he he' => by
    obtain ⟨c, rfl⟩ := he
    obtain ⟨c', rfl⟩ := he'
    exact transition_contDiffOn c c')

instance : ConnectedSpace (AddCircle (1 : ℝ)) :=
  (QuotientAddGroup.mk_surjective).connectedSpace (AddCircle.continuous_mk' 1)

instance : ConnectedSpace (Set.Ici (0 : ℝ)) :=
  Subtype.connectedSpace isConnected_Ici


lemma exists_apex (γ : ℝ → E3) (hγ : ContDiff ℝ ⊤ γ) :
    ∃ a : E3, ∀ s c : ℝ, γ s + c • deriv γ s ≠ a := by
  have hγ' : ContDiff ℝ ∞ γ := hγ.of_le le_top
  let tangent : ℝ × ℝ → E3 := fun p => γ p.1 + p.2 • deriv γ p.1
  have smoothDeriv : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ').2
  have smoothTangent : ContDiff ℝ ∞ tangent := by
    dsimp [tangent]
    fun_prop
  have dimension : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ E3 := by
    simp [Module.finrank_prod]
  obtain ⟨a, ha⟩ := (smoothTangent.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    |>.dense_compl_range_of_finrank_lt_finrank dimension).nonempty
  exact ⟨a, fun s c h => ha ⟨(s, c), h⟩⟩

/-- The cone map in coordinates. -/
def G (γ : ℝ → E3) (a : E3) (y : E2) : E3 := (1 + y 0) • (γ (y 1) - a) + a

/-- Its derivative. -/
def DG (γ : ℝ → E3) (a : E3) (y : E2) : E2 →L[ℝ] E3 :=
  (1 + y 0) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ (y 1))).comp
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)) +
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (γ (y 1) - a)

lemma G_contDiff (γ : ℝ → E3) (hγ : ContDiff ℝ ⊤ γ) (a : E3) : ContDiff ℝ ⊤ (G γ a) := by
  have h0 : ContDiff ℝ ⊤ (fun y : E2 => y 0) := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ⊤ (fun y : E2 => y 1) := contDiff_piLp_apply 2
  exact ((contDiff_const.add h0).smul ((hγ.comp h1).sub contDiff_const)).add contDiff_const

lemma hasFDerivAt_γ1 (γ : ℝ → E3) (hγ : ContDiff ℝ ⊤ γ) (a : E3) (y : E2) :
    HasFDerivAt (fun z : E2 => γ (z 1) - a)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ (y 1))).comp
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)) y := by
  have h1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1
  have hd : HasFDerivAt γ ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ (y 1))))
      (y 1) :=
    ((hγ.differentiable (by simp)) (y 1)).hasDerivAt.hasFDerivAt
  exact (hd.comp y h1).sub_const a

lemma hasFDerivAt_G (γ : ℝ → E3) (hγ : ContDiff ℝ ⊤ γ) (a : E3) (y : E2) :
    HasFDerivAt (G γ a) (DG γ a y) y := by
  have h0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0
  exact ((h0.const_add 1).smul (hasFDerivAt_γ1 γ hγ a y)).add_const a

lemma fderiv_G (γ : ℝ → E3) (hγ : ContDiff ℝ ⊤ γ) (a : E3) :
    fderiv ℝ (G γ a) = DG γ a := by
  funext y
  exact (hasFDerivAt_G γ hγ a y).fderiv

lemma DG_apply (γ : ℝ → E3) (a : E3) (y w : E2) :
    DG γ a y w = ((1 + y 0) * w 1) • deriv γ (y 1) + w 0 • (γ (y 1) - a) := by
  simp [DG, smul_smul]

lemma H_apply (γ : ℝ → E3) (hγ : ContDiff ℝ ⊤ γ) (a : E3) (x w : E2) :
    fderiv ℝ (fderiv ℝ (G γ a)) x w (EuclideanSpace.single 0 1) = w 1 • deriv γ (x 1) := by
  have hc : DifferentiableAt ℝ (fderiv ℝ (G γ a)) x :=
    ((G_contDiff γ hγ a).fderiv_right (m := 1) le_top).differentiable (by simp) x
  have key := fderiv_clm_apply hc (differentiableAt_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  have hfun : (fun y => fderiv ℝ (G γ a) y (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun z : E2 => γ (z 1) - a := by
    funext y
    rw [fderiv_G γ hγ a, DG_apply]
    simp
  rw [hfun, (hasFDerivAt_γ1 γ hγ a x).fderiv] at key
  have := congrArg (fun T : E2 →L[ℝ] E3 => T w) key
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] at this
  rw [← this]
  simp

/-- The cone map on the cylinder. -/
def coneF (γ : ℝ → E3) (hper : Function.Periodic γ 1) (a : E3) (p : Cyl) : E3 :=
  (1 + p.2.1) • ((hper.lift p.1 : E3) - a) + a

lemma coneF_continuous (γ : ℝ → E3) (hγc : Continuous γ) (hper : Function.Periodic γ 1)
    (a : E3) : Continuous (coneF γ hper a) := by
  have hl : Continuous (hper.lift : AddCircle (1 : ℝ) → E3) :=
    continuous_coinduced_dom.mpr hγc
  unfold coneF
  fun_prop

lemma h_eq (γ : ℝ → E3) (hper : Function.Periodic γ 1) (a : E3) (p : Cyl) :
    ∀ y ∈ range (𝓡∂ 2), (coneF γ hper a ∘ (extChartAt (𝓡∂ 2) p).symm) y = G γ a y := by
  intro y hy
  rw [extChartAt_coe_symm]
  simp only [comp_apply, chartAt_eq, chartC_symm_apply, coneF, G]
  rw [hper.lift_coe, I2_symm_val hy]

lemma x0_mem (p : Cyl) : extChartAt (𝓡∂ 2) p p ∈ range (𝓡∂ 2) := by
  rw [extChartAt_coe]
  exact mem_range_self _

theorem flat (γ : ℝ → E3) (hγ : ContDiff ℝ ⊤ γ) (hper : Function.Periodic γ 1)
    (hreg : ∀ t, deriv γ t ≠ 0) (a : E3) (ha : ∀ s c : ℝ, γ s + c • deriv γ s ≠ a) :
    ContMDiff (𝓡∂ 2) (𝓘(ℝ, E3)) ⊤ (coneF γ hper a) ∧
    ∀ p : Cyl,
      let chart := extChartAt (𝓡∂ 2) p
      let h : E2 → E3 := coneF γ hper a ∘ chart.symm
      let U := Set.range (𝓡∂ 2)
      let D := fderivWithin ℝ h U
      let L := D (chart p)
      let H := fderivWithin ℝ D U (chart p)
      Function.Injective L ∧
        ∀ ν : E3, (∀ v : E2, inner ℝ ν (L v) = 0) →
          let u := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
          let v := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
          inner ℝ ν (H u u) * inner ℝ ν (H v v) =
            inner ℝ ν (H u v) * inner ℝ ν (H v u) := by
  have hGd := G_contDiff γ hγ a
  constructor
  · intro p
    rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
    exact (hGd.contDiffWithinAt).congr (fun y hy => h_eq γ hper a p y hy)
      (h_eq γ hper a p _ (x0_mem p))
  · intro p
    dsimp only
    set x0 := extChartAt (𝓡∂ 2) p p with hx0
    have hx0U : x0 ∈ range (𝓡∂ 2) := x0_mem p
    have hD : EqOn (fderivWithin ℝ (coneF γ hper a ∘ (extChartAt (𝓡∂ 2) p).symm) (range (𝓡∂ 2)))
        (fderiv ℝ (G γ a)) (range (𝓡∂ 2)) := by
      intro y hy
      rw [fderivWithin_congr (fun z hz => h_eq γ hper a p z hz) (h_eq γ hper a p y hy)]
      exact ((hGd.differentiable (by simp)) y).fderivWithin ((𝓡∂ 2).uniqueDiffOn y hy)
    have hH : fderivWithin ℝ (fderivWithin ℝ (coneF γ hper a ∘ (extChartAt (𝓡∂ 2) p).symm)
        (range (𝓡∂ 2))) (range (𝓡∂ 2)) x0 = fderiv ℝ (fderiv ℝ (G γ a)) x0 := by
      rw [fderivWithin_congr hD (hD hx0U)]
      exact (((hGd.fderiv_right (m := 1) le_top).differentiable (by simp)) x0).fderivWithin
        ((𝓡∂ 2).uniqueDiffOn x0 hx0U)
    rw [hH, hD hx0U]
    have ht0 : 0 ≤ x0 0 := by
      rw [range_modelWithCornersEuclideanHalfSpace] at hx0U
      exact hx0U
    have hpos : (0 : ℝ) < 1 + x0 0 := by linarith
    constructor
    · rw [injective_iff_map_eq_zero]
      intro w hw0
      have hL : fderiv ℝ (G γ a) x0 = DG γ a x0 := (hasFDerivAt_G γ hγ a x0).fderiv
      have hw : DG γ a x0 w = 0 := by rw [← hL]; exact hw0
      rw [DG_apply] at hw
      have hα : w 0 = 0 := by
        by_contra hα
        apply ha (x0 1) (((1 + x0 0) * w 1) / w 0)
        have : γ (x0 1) + (((1 + x0 0) * w 1) / w 0) • deriv γ (x0 1) - a =
            (w 0)⁻¹ • (((1 + x0 0) * w 1) • deriv γ (x0 1) + w 0 • (γ (x0 1) - a)) := by
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul, div_eq_inv_mul]
          abel
        rw [hw, smul_zero] at this
        exact sub_eq_zero.mp this
      rw [hα, zero_smul, add_zero, smul_eq_zero] at hw
      have hβ : w 1 = 0 := by
        rcases hw with hw | hw
        · rcases mul_eq_zero.mp hw with h | h
          · linarith
          · exact h
        · exact absurd hw (hreg _)
      ext i
      fin_cases i
      · simpa using hα
      · simpa using hβ
    · intro ν hν
      simp only [fderiv_G γ hγ a] at hν
      have hνd : inner ℝ ν (deriv γ (x0 1)) = 0 := by
        have := hν (EuclideanSpace.single 1 1)
        rw [DG_apply] at this
        simp [inner_smul_right] at this
        rcases this with h | h
        · linarith
        · exact h
      rw [H_apply γ hγ a x0, H_apply γ hγ a x0]
      simp [hνd]

lemma mem_boundary (p : Cyl) : p ∈ (𝓡∂ 2).boundary Cyl ↔ p.2.1 = 0 := by
  change extChartAt (𝓡∂ 2) p p ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [range_modelWithCornersEuclideanHalfSpace, frontier_halfSpace]
  change (0 : ℝ) = ((chartC (cutOf p)) p).1 0 ↔ _
  rw [chartC_apply_val]
  simp [eq_comm]

def bdHomeo : (𝓡∂ 2).boundary Cyl ≃ₜ AddCircle (1 : ℝ) where
  toFun b := b.1.1
  invFun q := ⟨(q, ⟨0, Set.mem_Ici.mpr le_rfl⟩), (mem_boundary _).mpr rfl⟩
  left_inv b := by
    obtain ⟨⟨q, t, ht⟩, hb⟩ := b
    have : t = 0 := (mem_boundary _).mp hb
    subst this
    rfl
  right_inv q := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

def circEquiv (γ : ℝ → E3) (hper : Function.Periodic γ 1) (hinj : InjOn γ (Ico 0 1)) :
    AddCircle (1 : ℝ) ≃ range γ :=
  Equiv.ofBijective (fun q => ⟨hper.lift q, by
      obtain ⟨b, -, rfl⟩ := AddCircle.eq_coe_Ico q
      exact ⟨b, (hper.lift_coe b).symm⟩⟩) (by
    constructor
    · intro q₁ q₂ hq
      obtain ⟨b₁, hb₁, rfl⟩ := AddCircle.eq_coe_Ico q₁
      obtain ⟨b₂, hb₂, rfl⟩ := AddCircle.eq_coe_Ico q₂
      have hq' := congrArg Subtype.val hq
      simp only [hper.lift_coe] at hq'
      rw [hinj hb₁ hb₂ hq']
    · rintro ⟨_, t, rfl⟩
      exact ⟨(t : AddCircle (1 : ℝ)), Subtype.ext (hper.lift_coe t)⟩)

lemma circEquiv_continuous (γ : ℝ → E3) (hγc : Continuous γ) (hper : Function.Periodic γ 1)
    (hinj : InjOn γ (Ico 0 1)) : Continuous (circEquiv γ hper hinj) := by
  have hl : Continuous (hper.lift : AddCircle (1 : ℝ) → E3) :=
    continuous_coinduced_dom.mpr hγc
  exact continuous_induced_rng.mpr hl

def circHomeo (γ : ℝ → E3) (hγc : Continuous γ) (hper : Function.Periodic γ 1)
    (hinj : InjOn γ (Ico 0 1)) : AddCircle (1 : ℝ) ≃ₜ range γ :=
  (circEquiv γ hper hinj).toHomeomorphOfContinuousClosed
    (circEquiv_continuous γ hγc hper hinj)
    (circEquiv_continuous γ hγc hper hinj).isClosedMap

theorem spanning : type_of% @OMA.S_mo_479909.main := by
  intro γ hγ hper hinj hreg
  obtain ⟨a, ha⟩ := exists_apex γ hγ
  have hγc : Continuous γ := hγ.continuous
  refine ⟨Cyl, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isManifoldCyl, coneF γ hper a, flat γ hγ hper hreg a ha,
    bdHomeo.trans (circHomeo γ hγc hper hinj), ?_⟩
  intro x
  have hx : x.1.2.1 = 0 := (mem_boundary _).mp x.2
  simp only [coneF, hx, add_zero, one_smul, sub_add_cancel]
  rfl

end

end OMA.P_mo_479909

theorem OMA.solution : type_of% @OMA.S_mo_479909.main :=
  OMA.P_mo_479909.spanning
