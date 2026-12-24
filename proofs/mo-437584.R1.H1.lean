import OMAReductions.R_mo_437584_R1

namespace OMA.P_mo_437584_R1_H1

open Bundle Manifold MeasureTheory Set Filter
open scoped Bundle ContDiff Manifold Topology ENNReal
open OMA.S_mo_437584 (Space)

noncomputable section

/-- Canonical linear equivalence between `ℝ` and `Space 1`. -/
def lineToSpace1 : ℝ ≃L[ℝ] Space 1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm

/-- Helper: a real function with continuous derivative on an open interval is `C^1`. -/
lemma contDiffOn_one_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Ioo a b)) :
    ContDiffOn ℝ 1 f (Ioo a b) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt, ?_⟩
  refine hcont.congr fun t ht => ?_
  rw [derivWithin_of_isOpen isOpen_Ioo ht, (hderiv t ht).deriv]

/-- A `C^1` function on an open interval with `|g'(t)| = 1` everywhere has constant derivative. -/
lemma deriv_const_of_abs_eq_one {g : ℝ → ℝ} {a b t₀ : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b)
    (habs : ∀ t ∈ Ioo a b, |deriv g t| = 1) :
    ∀ t ∈ Ioo a b, deriv g t = deriv g t₀ := by
  have hcont : ContinuousOn (deriv g) (Ioo a b) := by
    have h1 := (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mp hg |>.2
    exact h1.congr fun t ht => (derivWithin_of_isOpen isOpen_Ioo ht).symm
  have hS_open : IsOpen {t ∈ Ioo a b | deriv g t = deriv g t₀} := by
    have hne : ∀ t ∈ Ioo a b, deriv g t = deriv g t₀ ↔ |deriv g t - deriv g t₀| < 1 := by
      intro t ht
      constructor
      · intro h; simp [h]
      · intro hlt
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (habs t ht) with h1 | h1 <;>
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (habs t₀ ht₀) with h2 | h2 <;>
        rw [h1, h2] at hlt ⊢ <;> norm_num at hlt
    have heq : {t ∈ Ioo a b | deriv g t = deriv g t₀} =
        Ioo a b ∩ (fun t => |deriv g t - deriv g t₀|) ⁻¹' Iio 1 := by
      ext t
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio]
      exact and_congr_right (hne t)
    rw [heq]
    exact ((hcont.sub continuousOn_const).abs).isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hT_open : IsOpen {t ∈ Ioo a b | deriv g t ≠ deriv g t₀} := by
    have heq : {t ∈ Ioo a b | deriv g t ≠ deriv g t₀} =
        Ioo a b ∩ (deriv g) ⁻¹' {deriv g t₀}ᶜ := by
      ext t; simp
    rw [heq]
    exact hcont.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hsub : Ioo a b ⊆ {t ∈ Ioo a b | deriv g t = deriv g t₀} ∪
      {t ∈ Ioo a b | deriv g t ≠ deriv g t₀} := fun t ht => by
    by_cases h : deriv g t = deriv g t₀
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hdisj : Disjoint {t ∈ Ioo a b | deriv g t = deriv g t₀}
      {t ∈ Ioo a b | deriv g t ≠ deriv g t₀} :=
    disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hleft := (isPreconnected_Ioo (a := a) (b := b)).subset_left_of_subset_union
    hS_open hT_open hdisj hsub ⟨t₀, ht₀, ⟨ht₀, rfl⟩⟩
  intro t ht
  exact (hleft ht).2

lemma mfderiv_real_apply_one (g : ℝ → ℝ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t (1 : TangentSpace 𝓘(ℝ, ℝ) t) = deriv g t := by
  rw [mfderiv_eq_fderiv]
  rfl

section BasicManifold

variable {M : Type} [MetricSpace M] [ChartedSpace (Space 1) M]

/-- Velocity vector of a curve `f : ℝ → M` at `t : ℝ`, packaged in the tangent bundle. -/
def vel (f : ℝ → M) (t : ℝ) : TangentBundle 𝓘(ℝ, Space 1) M :=
  tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (TotalSpace.mk' ℝ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))

lemma vel_proj (f : ℝ → M) (t : ℝ) : (vel f t).proj = f t := rfl

lemma vel_snd (f : ℝ → M) (t : ℝ) :
    (vel f t).2 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t (1 : TangentSpace 𝓘(ℝ, ℝ) t) := rfl

lemma vel_congr_of_eventuallyEq {f₁ f₂ : ℝ → M} {t : ℝ} (h : f₁ =ᶠ[𝓝 t] f₂) :
    vel f₁ t = vel f₂ t := by
  refine TotalSpace.ext h.eq_of_nhds ?_
  change HEq (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))
  have hmd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ t = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ t :=
    h.mfderiv_eq
  exact heq_of_eq (congrArg (fun L => L (1 : TangentSpace 𝓘(ℝ, ℝ) t)) hmd)

lemma mfderiv_comp_real_apply_one {f : ℝ → M} {g : ℝ → ℝ} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (g t))
    (hg : DifferentiableAt ℝ g t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (f ∘ g) t (1 : TangentSpace 𝓘(ℝ, ℝ) t) =
      deriv g t • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (g t) (1 : TangentSpace 𝓘(ℝ, ℝ) (g t)) := by
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t :=
    mdifferentiableAt_iff_differentiableAt.mpr hg
  have hcomp := mfderiv_comp t hf hg_md
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (f ∘ g) t (1 : TangentSpace 𝓘(ℝ, ℝ) t) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (g t)
        (deriv g t • (1 : TangentSpace 𝓘(ℝ, ℝ) (g t))) := by
    have h0 := congrArg (fun L => L (1 : TangentSpace 𝓘(ℝ, ℝ) t)) hcomp
    dsimp only [ContinuousLinearMap.comp_apply] at h0
    refine h0.trans ?_
    congr 1
    exact (mfderiv_real_apply_one g t).trans (mul_one (deriv g t)).symm
  exact h1.trans (map_smul _ _ _)

/-- Velocity of a shifted curve `s ↦ f (s + c)` equals the velocity of `f` at `t + c`. -/
lemma vel_comp_add_const {f : ℝ → M} {c t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (t + c)) :
    vel (fun s => f (s + c)) t = vel f (t + c) := by
  have hadd_d : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
  have hadd_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + c) t :=
    mdifferentiableAt_iff_differentiableAt.mpr hadd_d.differentiableAt
  change tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (f ∘ fun s : ℝ => s + c)
    (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) = _
  rw [tangentMap_comp_at _ hf hadd_md]
  congr 1
  refine TotalSpace.ext rfl ?_
  have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + c) t (1 : TangentSpace 𝓘(ℝ, ℝ) t) =
      (1 : TangentSpace 𝓘(ℝ, ℝ) (t + c)) :=
    (mfderiv_real_apply_one _ _).trans hadd_d.deriv
  exact heq_of_eq hval

end BasicManifold

section UnitChartDefs

variable {M : Type} [MetricSpace M]
  [ChartedSpace (Space 1) M] [IsManifold 𝓘(ℝ, Space 1) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]

/-- A `C^1` unit-speed local coordinate chart from an open interval `(a, b)` into `M`. -/
structure UnitChart (M : Type) [MetricSpace M]
    [ChartedSpace (Space 1) M] [IsManifold 𝓘(ℝ, Space 1) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)] where
  toOPH : OpenPartialHomeomorph ℝ M
  a : ℝ
  b : ℝ
  hab : a < b
  source_eq : toOPH.source = Ioo a b
  contMDiff_toFun : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 toOPH (Ioo a b)
  contMDiff_invFun : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) 1 toOPH.symm toOPH.target
  unit_speed : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) toOPH t 1‖ = 1

lemma UnitChart.mdifferentiableAt_toFun (U : UnitChart M) {t : ℝ} (ht : t ∈ Ioo U.a U.b) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH t :=
  (U.contMDiff_toFun t ht).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt
    (isOpen_Ioo.mem_nhds ht)

lemma UnitChart.mdifferentiableAt_invFun (U : UnitChart M) {x : M} (hx : x ∈ U.toOPH.target) :
    MDifferentiableAt 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) U.toOPH.symm x :=
  (U.contMDiff_invFun x hx).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt
    (U.toOPH.open_target.mem_nhds hx)

/-- Affine reparametrization (`t ↦ σ * t + c`, `σ ∈ {1, -1}`) and restriction of a `UnitChart`. -/
def UnitChart.affine (U : UnitChart M) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (c a' b' : ℝ)
    (hab' : a' < b') (hsub : ∀ t ∈ Ioo a' b', σ * t + c ∈ Ioo U.a U.b) : UnitChart M := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let aff : ℝ ≃ₜ ℝ :=
    { toFun := fun t => σ * t + c
      invFun := fun s => σ * (s - c)
      left_inv := fun t => by
        dsimp only
        calc σ * (σ * t + c - c) = (σ * σ) * t := by ring
          _ = t := by rw [hσ2, one_mul]
      right_inv := fun s => by
        dsimp only
        calc σ * (σ * (s - c)) + c = (σ * σ) * (s - c) + c := by ring
          _ = s := by rw [hσ2, one_mul]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e_dom : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.ofSet (Ioo a' b') isOpen_Ioo
  let e : OpenPartialHomeomorph ℝ M := (e_dom.trans aff.toOpenPartialHomeomorph).trans U.toOPH
  have hsrc : e.source = Ioo a' b' := by
    ext t
    simp only [e, e_dom, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.ofSet_source,
      Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.ofSet_apply,
      mem_inter_iff, mem_preimage, mem_univ, and_true, U.source_eq]
    change t ∈ Ioo a' b' ∧ σ * t + c ∈ Ioo U.a U.b ↔ t ∈ Ioo a' b'
    exact ⟨fun h => h.1, fun ht => ⟨ht, hsub t ht⟩⟩
  have hsub_tgt : e.target ⊆ U.toOPH.target := fun x hx => by
    have hx' : x ∈ U.toOPH.target ∩ U.toOPH.symm ⁻¹' (e_dom.trans aff.toOpenPartialHomeomorph).target := by
      simpa only [e, OpenPartialHomeomorph.trans_target] using hx
    exact hx'.1
  have hfun : (e : ℝ → M) = U.toOPH ∘ (fun r : ℝ => σ * r + c) := rfl
  refine
    { toOPH := e
      a := a'
      b := b'
      hab := hab'
      source_eq := hsrc
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_
      unit_speed := ?_ }
  · have haff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => σ * t + c) (Ioo a' b') := by
      rw [contMDiffOn_iff_contDiffOn]
      exact (contDiff_const.mul contDiff_id |>.add contDiff_const).contDiffOn
    exact U.contMDiff_toFun.comp haff (fun t ht => hsub t ht)
  · have haff_inv : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => σ * (s - c)) (Ioo U.a U.b) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn
    have hinv_u : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) 1 U.toOPH.symm e.target :=
      U.contMDiff_invFun.mono hsub_tgt
    have hmaps : MapsTo U.toOPH.symm e.target (Ioo U.a U.b) := fun x hx => by
      rw [← U.source_eq]
      exact U.toOPH.map_target (hsub_tgt hx)
    exact haff_inv.comp hinv_u hmaps
  · intro t ht
    have haff_d : HasDerivAt (fun r : ℝ => σ * r + c) σ t := by
      simpa using ((hasDerivAt_id t).const_mul σ).add_const c
    have hcomp := mfderiv_comp_real_apply_one (f := U.toOPH) (g := fun r : ℝ => σ * r + c)
      (U.mdifferentiableAt_toFun (hsub t ht)) haff_d.differentiableAt
    rw [haff_d.deriv] at hcomp
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (U.toOPH ∘ fun r : ℝ => σ * r + c) t 1‖ = 1
    rw [hcomp, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul, U.unit_speed _ (hsub t ht)]

/-! ### Stage 1: Local `C^1` unit-speed parametrizations -/

/-- Stage 1: Around every point `x₀ : M`, there exists a `C^1` unit-speed local coordinate chart
`U` defined on `(-ε, ε)` with `U.toOPH 0 = x₀`. -/
lemma exists_unitChart_at
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    (x₀ : M) :
    ∃ (ε : ℝ) (U : UnitChart M), 0 < ε ∧ U.a = -ε ∧ U.b = ε ∧ U.toOPH 0 = x₀ := by
  let ψ : OpenPartialHomeomorph M (Space 1) := chartAt (Space 1) x₀
  let t₀ : ℝ := lineToSpace1.symm (ψ x₀)
  have ht₀_mem : t₀ ∈ lineToSpace1 ⁻¹' ψ.target := by
    simp only [mem_preimage, t₀, ContinuousLinearEquiv.apply_symm_apply]
    exact ψ.map_source (mem_chart_source (Space 1) x₀)
  have hopen_pre : IsOpen (lineToSpace1 ⁻¹' ψ.target) :=
    ψ.open_target.preimage lineToSpace1.continuous
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre t₀ ht₀_mem
  have hab_sub : Ioo (t₀ - r) (t₀ + r) ⊆ lineToSpace1 ⁻¹' ψ.target := by
    intro t ht
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_sub : Icc (t₀ - r / 2) (t₀ + r / 2) ⊆ Ioo (t₀ - r) (t₀ + r) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ha't₀ : t₀ - r / 2 < t₀ := by linarith
  have ht₀b' : t₀ < t₀ + r / 2 := by linarith
  have ha'b' : t₀ - r / 2 < t₀ + r / 2 := by linarith
  let c : ℝ → M := fun t => ψ.symm (lineToSpace1 t)
  have hc_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) ∞ c (Ioo (t₀ - r) (t₀ + r)) := by
    have hL : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) ∞ (lineToSpace1 : ℝ → Space 1)
        (Ioo (t₀ - r) (t₀ + r)) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact lineToSpace1.contDiff.contDiffOn
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, Space 1)) (H := Space 1) (x := x₀)).comp
      hL (fun t ht => hab_sub ht)
  let v : ∀ t : ℝ, TangentSpace 𝓘(ℝ, Space 1) (c t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c t 1
  have hv_ne : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), v t ≠ 0 := by
    intro t ht hv0
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c t :=
      (hc_smooth t ht).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
        (isOpen_Ioo.mem_nhds ht)
    have hct_src : c t ∈ ψ.source := ψ.map_target (hab_sub ht)
    have hψ_md : MDifferentiableAt 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) (fun x => lineToSpace1.symm (ψ x)) (c t) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) ψ (c t) :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Space 1)) (H := Space 1) (n := ∞) (x := x₀) (c t)
          hct_src).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
            (ψ.open_source.mem_nhds hct_src)
      have h2 : MDifferentiableAt 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) (lineToSpace1.symm : Space 1 → ℝ) (ψ (c t)) :=
        mdifferentiableAt_iff_differentiableAt.mpr lineToSpace1.symm.differentiableAt
      exact h2.comp (c t) h1
    have hev : (fun s => lineToSpace1.symm (ψ (c s))) =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [c, id_eq, ψ.right_inv (hab_sub hs), ContinuousLinearEquiv.symm_apply_apply]
    have hcomp := mfderiv_comp t hψ_md hc_md
    have heq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t =
        (mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) (fun x => lineToSpace1.symm (ψ x)) (c t)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c t) :=
      hev.mfderiv_eq.symm.trans hcomp
    have h1 := congrArg (fun L => L (1 : TangentSpace 𝓘(ℝ, ℝ) t)) heq
    rw [mfderiv_id] at h1
    change (1 : ℝ) =
      mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) (fun x => lineToSpace1.symm (ψ x)) (c t) (v t) at h1
    rw [hv0, map_zero] at h1
    change (1 : ℝ) = (0 : ℝ) at h1
    norm_num at h1
  let h : ℝ → ℝ := fun t => inner ℝ (v t) (v t)
  have hh_pos : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), 0 < h t :=
    fun t ht => real_inner_self_pos.mpr (hv_ne t ht)
  have hh_cont : ContinuousOn h (Ioo (t₀ - r) (t₀ + r)) := by
    have htm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Space 1).prod 𝓘(ℝ, Space 1)) ∞
        (tangentMapWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c (Ioo (t₀ - r) (t₀ + r)))
        (π ℝ (TangentSpace 𝓘(ℝ, ℝ)) ⁻¹' Ioo (t₀ - r) (t₀ + r)) :=
      hc_smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) isOpen_Ioo.uniqueMDiffOn
    have hsec : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun t : ℝ => TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) t (1 : TangentSpace 𝓘(ℝ, ℝ) t))
        (Ioo (t₀ - r) (t₀ + r)) := by
      intro t _
      rw [contMDiffWithinAt_section]
      refine contMDiffWithinAt_const (c := (1 : ℝ)) |>.congr (fun x _ => ?_) ?_
      · simp [mfld_simps]; rfl
      · simp [mfld_simps]; rfl
    have hvc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, Space 1).prod 𝓘(ℝ, Space 1)) ∞
        (fun t : ℝ => TotalSpace.mk' (Space 1) (E := fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)
          (c t) (v t))
        (Ioo (t₀ - r) (t₀ + r)) := by
      have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, Space 1).prod 𝓘(ℝ, Space 1)) ∞
          (fun t : ℝ => tangentMapWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c (Ioo (t₀ - r) (t₀ + r))
            (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)))
          (Ioo (t₀ - r) (t₀ + r)) :=
        htm.comp hsec (fun t ht => ht)
      refine hcomp.congr fun t ht => ?_
      refine TotalSpace.ext rfl ?_
      change HEq (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c t 1)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c (Ioo (t₀ - r) (t₀ + r)) t 1)
      exact heq_of_eq (by rw [mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)])
    exact (hvc.inner_bundle hvc).continuousOn
  let σ : ℝ → ℝ := fun t => Real.sqrt (h t)
  have hσ_pos : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), 0 < σ t :=
    fun t ht => Real.sqrt_pos.mpr (hh_pos t ht)
  have hσ_cont : ContinuousOn σ (Ioo (t₀ - r) (t₀ + r)) := hh_cont.sqrt
  have hσ_norm : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), σ t = ‖v t‖ :=
    fun t _ => (norm_eq_sqrt_real_inner (v t)).symm
  let s : ℝ → ℝ := fun t => ∫ u in t₀..t, σ u
  have hs_t₀ : s t₀ = 0 := intervalIntegral.integral_same
  have hs_deriv : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt s (σ t) t := by
    intro t ht
    have huIcc : uIcc t₀ t ⊆ Ioo (t₀ - r) (t₀ + r) := by
      intro x hx
      rcases le_total t₀ t with hle | hle
      · rw [uIcc_of_le hle] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
      · rw [uIcc_of_ge hle] at hx
        exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩
    have hint : IntervalIntegrable σ volume t₀ t :=
      (hσ_cont.mono huIcc).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter σ (𝓝 t) volume := by
      have h1 := hσ_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioo t
      rwa [isOpen_Ioo.nhdsWithin_eq ht] at h1
    exact intervalIntegral.integral_hasDerivAt_right hint hsm
      (hσ_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hs_c1 : ContDiffOn ℝ 1 s (Ioo (t₀ - r) (t₀ + r)) :=
    contDiffOn_one_of_hasDerivAt hs_deriv hσ_cont
  have hs_mono : StrictMonoOn s (Icc (t₀ - r / 2) (t₀ + r / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hs_c1.continuousOn.mono hIcc_sub) ?_
    intro t ht
    rw [interior_Icc] at ht
    have htab : t ∈ Ioo (t₀ - r) (t₀ + r) := hIcc_sub ⟨ht.1.le, ht.2.le⟩
    rw [(hs_deriv t htab).deriv]
    exact hσ_pos t htab
  have hs_img : s '' Ioo (t₀ - r / 2) (t₀ + r / 2) = Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) :=
    (hs_c1.continuousOn.mono hIcc_sub).image_Ioo_of_strictMonoOn ha'b'.le hs_mono
  have hsa'_neg : s (t₀ - r / 2) < 0 :=
    hs_t₀ ▸ hs_mono ⟨le_rfl, ha'b'.le⟩ ⟨ha't₀.le, ht₀b'.le⟩ ha't₀
  have hsb'_pos : 0 < s (t₀ + r / 2) :=
    hs_t₀ ▸ hs_mono ⟨ha't₀.le, ht₀b'.le⟩ ⟨ha'b'.le, le_rfl⟩ ht₀b'
  let ε : ℝ := min (-s (t₀ - r / 2)) (s (t₀ + r / 2))
  have hε_pos : 0 < ε := lt_min (neg_pos.mpr hsa'_neg) hsb'_pos
  have hε_sub : Ioo (-ε) ε ⊆ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) := fun y hy =>
    ⟨by linarith [min_le_left (-s (t₀ - r / 2)) (s (t₀ + r / 2)), hy.1],
     by linarith [min_le_right (-s (t₀ - r / 2)) (s (t₀ + r / 2)), hy.2]⟩
  let s_sub : Ioo (t₀ - r / 2) (t₀ + r / 2) → Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) := fun t =>
    ⟨s t.1, hs_img ▸ mem_image_of_mem s t.2⟩
  have hs_sub_mono : StrictMono s_sub := fun x y hxy =>
    hs_mono ⟨x.2.1.le, x.2.2.le⟩ ⟨y.2.1.le, y.2.2.le⟩ hxy
  have hs_sub_surj : Function.Surjective s_sub := fun y => by
    have hy : y.1 ∈ s '' Ioo (t₀ - r / 2) (t₀ + r / 2) := hs_img.symm ▸ y.2
    rcases hy with ⟨t, ht, hst⟩
    exact ⟨⟨t, ht⟩, Subtype.ext hst⟩
  let h_iso : Ioo (t₀ - r / 2) (t₀ + r / 2) ≃ₜ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) :=
    (hs_sub_mono.orderIsoOfSurjective s_sub hs_sub_surj).toHomeomorph
  let u : ℝ → ℝ := fun y =>
    if hy : y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) then (h_iso.symm ⟨y, hy⟩ : ℝ) else t₀
  have hu_mem : ∀ y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)), u y ∈ Ioo (t₀ - r / 2) (t₀ + r / 2) :=
    fun y hy => by simp only [u, dif_pos hy]; exact (h_iso.symm ⟨y, hy⟩).2
  have hsu : ∀ y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)), s (u y) = y := fun y hy => by
    simp only [u, dif_pos hy]
    exact congrArg Subtype.val (h_iso.apply_symm_apply ⟨y, hy⟩)
  have hus : ∀ t ∈ Ioo (t₀ - r / 2) (t₀ + r / 2), u (s t) = t := fun t ht => by
    have hst : s t ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) := hs_img ▸ mem_image_of_mem s ht
    simp only [u, dif_pos hst]
    exact congrArg Subtype.val (h_iso.symm_apply_apply ⟨t, ht⟩)
  have hu_cont : ContinuousOn u (Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2))) := by
    have h1 : Continuous (fun y : Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) => (h_iso.symm y : ℝ)) :=
      continuous_subtype_val.comp h_iso.symm.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    refine h1.congr fun y => ?_
    simp only [domRestrict_apply, u, dif_pos y.2]
  have hu_deriv : ∀ y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)), HasDerivAt u (σ (u y))⁻¹ y := by
    intro y hy
    have huy_ab : u y ∈ Ioo (t₀ - r) (t₀ + r) :=
      hIcc_sub ⟨(hu_mem y hy).1.le, (hu_mem y hy).2.le⟩
    exact (hs_deriv (u y) huy_ab).of_local_left_inverse
      (hu_cont.continuousAt (isOpen_Ioo.mem_nhds hy))
      (hσ_pos (u y) huy_ab).ne'
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hsu)
  have hu_c1 : ContDiffOn ℝ 1 u (Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2))) := by
    refine contDiffOn_one_of_hasDerivAt hu_deriv ?_
    refine ContinuousOn.inv₀ (hσ_cont.comp hu_cont fun y hy =>
      hIcc_sub ⟨(hu_mem y hy).1.le, (hu_mem y hy).2.le⟩) ?_
    intro y hy
    exact (hσ_pos (u y) (hIcc_sub ⟨(hu_mem y hy).1.le, (hu_mem y hy).2.le⟩)).ne'
  let s_oph : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := s
      invFun := u
      source := Ioo (t₀ - r / 2) (t₀ + r / 2)
      target := Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2))
      map_source' := fun t ht => hs_img ▸ mem_image_of_mem s ht
      map_target' := hu_mem
      left_inv' := hus
      right_inv' := hsu
      open_source := isOpen_Ioo
      open_target := isOpen_Ioo
      continuousOn_toFun := hs_c1.continuousOn.mono (fun t ht => hIcc_sub ⟨ht.1.le, ht.2.le⟩)
      continuousOn_invFun := hu_cont }
  let e_dom : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.ofSet (Ioo (-ε) ε) isOpen_Ioo
  let e_u : OpenPartialHomeomorph ℝ ℝ := e_dom.trans s_oph.symm
  let e_c : OpenPartialHomeomorph ℝ M := lineToSpace1.toHomeomorph.toOpenPartialHomeomorph.trans ψ.symm
  let e : OpenPartialHomeomorph ℝ M := e_u.trans e_c
  have he_src : e.source = Ioo (-ε) ε := by
    ext y
    simp only [e, e_u, e_dom, e_c, s_oph, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.ofSet_source, OpenPartialHomeomorph.ofSet_apply,
      OpenPartialHomeomorph.symm_source, Homeomorph.toOpenPartialHomeomorph_source,
      mem_inter_iff, mem_preimage, mem_univ, true_and]
    change (y ∈ Ioo (-ε) ε ∧ y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2))) ∧
      lineToSpace1 (u y) ∈ ψ.target ↔ y ∈ Ioo (-ε) ε
    refine ⟨fun h => h.1.1, fun hy => ⟨⟨hy, hε_sub hy⟩, ?_⟩⟩
    exact hab_sub (hIcc_sub ⟨(hu_mem y (hε_sub hy)).1.le, (hu_mem y (hε_sub hy)).2.le⟩)
  have he_tgt_sub : e.target ⊆ ψ.source := fun x hx => by
    have hx' : x ∈ e_c.target ∩ e_c.symm ⁻¹' e_u.target := by
      simpa only [e, OpenPartialHomeomorph.trans_target] using hx
    have hx'' : x ∈ ψ.symm.target ∩ ψ.symm.symm ⁻¹' lineToSpace1.toHomeomorph.toOpenPartialHomeomorph.target := by
      simpa only [e_c, OpenPartialHomeomorph.trans_target] using hx'.1
    exact hx''.1
  have he_maps_ab : MapsTo (fun x => lineToSpace1.symm (ψ x)) e.target (Ioo (t₀ - r) (t₀ + r)) := by
    intro x hx
    have h1 : e.symm x ∈ Ioo (-ε) ε := he_src ▸ e.map_target hx
    have hx_eq : e (e.symm x) = x := e.right_inv hx
    have hu_in : u (e.symm x) ∈ Ioo (t₀ - r / 2) (t₀ + r / 2) := hu_mem _ (hε_sub h1)
    have h_ab : u (e.symm x) ∈ Ioo (t₀ - r) (t₀ + r) := hIcc_sub ⟨hu_in.1.le, hu_in.2.le⟩
    have hval : lineToSpace1.symm (ψ x) = u (e.symm x) := by
      have h2 : e (e.symm x) = ψ.symm (lineToSpace1 (u (e.symm x))) := rfl
      calc lineToSpace1.symm (ψ x)
          = lineToSpace1.symm (ψ (e (e.symm x))) := by rw [hx_eq]
        _ = lineToSpace1.symm (ψ (ψ.symm (lineToSpace1 (u (e.symm x))))) := by rw [h2]
        _ = u (e.symm x) := by
            rw [ψ.right_inv (hab_sub h_ab), ContinuousLinearEquiv.symm_apply_apply]
    change lineToSpace1.symm (ψ x) ∈ Ioo (t₀ - r) (t₀ + r)
    rwa [hval]
  refine ⟨ε,
    { toOPH := e
      a := -ε
      b := ε
      hab := by linarith
      source_eq := he_src
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_
      unit_speed := ?_ },
    hε_pos, rfl, rfl, ?_⟩
  · have hu_md : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 u (Ioo (-ε) ε) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact hu_c1.mono hε_sub
    exact (hc_smooth.of_le (by simp)).comp hu_md fun y hy =>
      hIcc_sub ⟨(hu_mem y (hε_sub hy)).1.le, (hu_mem y (hε_sub hy)).2.le⟩
  · have hψ_md : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) 1 (fun x => lineToSpace1.symm (ψ x)) e.target := by
      have h1 : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) 1 ψ e.target :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Space 1)) (H := Space 1) (n := ∞) (x := x₀)).of_le
          (by simp)).mono he_tgt_sub
      have h2 : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) 1 (lineToSpace1.symm : Space 1 → ℝ) ψ.target := by
        rw [contMDiffOn_iff_contDiffOn]
        exact lineToSpace1.symm.contDiff.contDiffOn
      exact h2.comp h1 fun x hx => ψ.map_source (he_tgt_sub hx)
    exact (contMDiffOn_iff_contDiffOn.mpr hs_c1).comp hψ_md he_maps_ab
  · intro y hy
    have hy' : y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) := hε_sub hy
    have huy_ab : u y ∈ Ioo (t₀ - r) (t₀ + r) := hIcc_sub ⟨(hu_mem y hy').1.le, (hu_mem y hy').2.le⟩
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c (u y) :=
      (hc_smooth (u y) huy_ab).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
        (isOpen_Ioo.mem_nhds huy_ab)
    have hu_d := hu_deriv y hy'
    have hcomp := mfderiv_comp_real_apply_one hc_md hu_d.differentiableAt
    rw [hu_d.deriv] at hcomp
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (c ∘ u) y 1‖ = 1
    rw [hcomp, norm_smul, Real.norm_eq_abs, ← hσ_norm (u y) huy_ab,
      abs_of_pos (inv_pos.mpr (hσ_pos (u y) huy_ab)), inv_mul_cancel₀ (hσ_pos (u y) huy_ab).ne']
  · change ψ.symm (lineToSpace1 (u 0)) = x₀
    have hu0 : u 0 = t₀ := by
      rw [← hs_t₀]
      exact hus t₀ ⟨ha't₀, ht₀b'⟩
    rw [hu0]
    simp only [t₀, ContinuousLinearEquiv.apply_symm_apply]
    exact ψ.left_inv (mem_chart_source (Space 1) x₀)

/-! ### Stage 2: 1D unit-speed tangent dichotomy and rigidity -/

/-- Pullback of a `C^1` unit-speed curve into a `UnitChart` has derivative `±1`. -/
lemma abs_deriv_chart_comp {U : UnitChart M} {f : ℝ → M} {a b t : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f (Ioo a b)) (ht : t ∈ Ioo a b)
    (hs : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t 1‖ = 1)
    (hft : f t ∈ U.toOPH.target) :
    |deriv (U.toOPH.symm ∘ f) t| = 1 := by
  let g : ℝ → ℝ := U.toOPH.symm ∘ f
  have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t :=
    (hf t ht).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt (isOpen_Ioo.mem_nhds ht)
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t := (U.mdifferentiableAt_invFun hft).comp t hf_md
  have hg_diff : DifferentiableAt ℝ g t := mdifferentiableAt_iff_differentiableAt.mp hg_md
  have hgt_src : g t ∈ Ioo U.a U.b := by
    rw [← U.source_eq]
    exact U.toOPH.map_target hft
  have hev : f =ᶠ[𝓝 t] U.toOPH ∘ g := by
    filter_upwards [hf_md.continuousAt.preimage_mem_nhds (U.toOPH.open_target.mem_nhds hft)] with r hr
    exact (U.toOPH.right_inv hr).symm
  have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t 1‖ =
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (U.toOPH ∘ g) t 1‖ :=
    congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖) (vel_congr_of_eventuallyEq hev)
  rw [hs, mfderiv_comp_real_apply_one (U.mdifferentiableAt_toFun hgt_src) hg_diff,
      norm_smul, Real.norm_eq_abs, U.unit_speed (g t) hgt_src, mul_one] at hnorm_eq
  exact hnorm_eq.symm

/-- Reconstructing `vel f t` from chart coordinates `(g t, deriv g t)`. -/
lemma vel_eq_tangentMap_chart {U : UnitChart M} {f : ℝ → M} {a b t : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f (Ioo a b)) (ht : t ∈ Ioo a b)
    (hft : f t ∈ U.toOPH.target) :
    vel f t = tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH
      (TotalSpace.mk' ℝ ((U.toOPH.symm ∘ f) t) (deriv (U.toOPH.symm ∘ f) t)) := by
  let g : ℝ → ℝ := U.toOPH.symm ∘ f
  have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t :=
    (hf t ht).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt (isOpen_Ioo.mem_nhds ht)
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t := (U.mdifferentiableAt_invFun hft).comp t hf_md
  have hgt_src : g t ∈ Ioo U.a U.b := by
    rw [← U.source_eq]
    exact U.toOPH.map_target hft
  have hev : f =ᶠ[𝓝 t] U.toOPH ∘ g := by
    filter_upwards [hf_md.continuousAt.preimage_mem_nhds (U.toOPH.open_target.mem_nhds hft)] with r hr
    exact (U.toOPH.right_inv hr).symm
  rw [vel_congr_of_eventuallyEq hev]
  unfold vel
  rw [tangentMap_comp_at _ (U.mdifferentiableAt_toFun hgt_src) hg_md]
  congr 1
  refine TotalSpace.ext rfl ?_
  change HEq (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) (deriv g t)
  exact heq_of_eq (mfderiv_real_apply_one g t)

/-- Reading chart coordinates `(g t, deriv g t)` from `vel f t`. -/
lemma tangentMap_chart_symm_vel {U : UnitChart M} {f : ℝ → M} {a b t : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f (Ioo a b)) (ht : t ∈ Ioo a b)
    (hft : f t ∈ U.toOPH.target) :
    tangentMap 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) U.toOPH.symm (vel f t) =
      TotalSpace.mk' ℝ ((U.toOPH.symm ∘ f) t) (deriv (U.toOPH.symm ∘ f) t) := by
  let g : ℝ → ℝ := U.toOPH.symm ∘ f
  have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t :=
    (hf t ht).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt (isOpen_Ioo.mem_nhds ht)
  unfold vel
  rw [← tangentMap_comp_at _ (U.mdifferentiableAt_invFun hft) hf_md]
  refine TotalSpace.ext rfl ?_
  change HEq (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) (deriv g t)
  exact heq_of_eq (mfderiv_real_apply_one g t)

/-- Stage 2 (Unsigned Rigidity): Two `C^1` unit-speed curves on `(a, b)` matching in position
and velocity at one point `t₀ ∈ (a, b)` match everywhere on `(a, b)`. -/
lemma unit_speed_unique_on_Ioo
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    {f₁ f₂ : ℝ → M} {a b t₀ : ℝ}
    (hf₁ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₁ (Ioo a b))
    (hf₂ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂ (Ioo a b))
    (hs₁ : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ t 1‖ = 1)
    (hs₂ : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ t 1‖ = 1)
    (ht₀ : t₀ ∈ Ioo a b) (hvel₀ : vel f₁ t₀ = vel f₂ t₀) :
    ∀ t ∈ Ioo a b, vel f₁ t = vel f₂ t := by
  let S : Set ℝ := {t ∈ Ioo a b | vel f₁ t = vel f₂ t}
  let T : Set ℝ := {t ∈ Ioo a b | vel f₁ t ≠ vel f₂ t}
  have hlocal : ∀ r ∈ Ioo a b, f₁ r = f₂ r →
      ∃ δ > 0, Ioo (r - δ) (r + δ) ⊆ Ioo a b ∧
        (r ∈ S → Ioo (r - δ) (r + δ) ⊆ S) ∧
        (r ∈ T → Ioo (r - δ) (r + δ) ⊆ T) := by
    intro r hr hfr
    obtain ⟨ε, U, hε, haU, hbU, hU0⟩ := exists_unitChart_at (M := M) (f₁ r)
    have h1tgt : f₁ r ∈ U.toOPH.target := by
      rw [← hU0]
      exact U.toOPH.map_source (by rw [U.source_eq, haU, hbU]; exact ⟨by linarith, hε⟩)
    have h2tgt : f₂ r ∈ U.toOPH.target := hfr ▸ h1tgt
    have hopen1 : IsOpen (Ioo a b ∩ f₁ ⁻¹' U.toOPH.target) :=
      hf₁.continuousOn.isOpen_inter_preimage isOpen_Ioo U.toOPH.open_target
    have hopen2 : IsOpen (Ioo a b ∩ f₂ ⁻¹' U.toOPH.target) :=
      hf₂.continuousOn.isOpen_inter_preimage isOpen_Ioo U.toOPH.open_target
    have hopen_int : IsOpen ((Ioo a b ∩ f₁ ⁻¹' U.toOPH.target) ∩ (Ioo a b ∩ f₂ ⁻¹' U.toOPH.target)) :=
      hopen1.inter hopen2
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_int r ⟨⟨hr, h1tgt⟩, ⟨hr, h2tgt⟩⟩
    have hJ_sub_ab : Ioo (r - δ) (r + δ) ⊆ Ioo a b := fun t ht => by
      have hm : t ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hδ_sub hm).1.1
    have hJ_tgt1 : MapsTo f₁ (Ioo (r - δ) (r + δ)) U.toOPH.target := fun t ht => by
      have hm : t ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hδ_sub hm).1.2
    have hJ_tgt2 : MapsTo f₂ (Ioo (r - δ) (r + δ)) U.toOPH.target := fun t ht => by
      have hm : t ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hδ_sub hm).2.2
    let g₁ : ℝ → ℝ := U.toOPH.symm ∘ f₁
    let g₂ : ℝ → ℝ := U.toOPH.symm ∘ f₂
    have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Ioo (r - δ) (r + δ)) :=
      contMDiffOn_iff_contDiffOn.mp (U.contMDiff_invFun.comp (hf₁.mono hJ_sub_ab) hJ_tgt1)
    have hg₂_c1 : ContDiffOn ℝ 1 g₂ (Ioo (r - δ) (r + δ)) :=
      contMDiffOn_iff_contDiffOn.mp (U.contMDiff_invFun.comp (hf₂.mono hJ_sub_ab) hJ_tgt2)
    have hrJ : r ∈ Ioo (r - δ) (r + δ) := ⟨by linarith, by linarith⟩
    have hdg₁ : ∀ t ∈ Ioo (r - δ) (r + δ), deriv g₁ t = deriv g₁ r :=
      deriv_const_of_abs_eq_one hg₁_c1 hrJ fun t ht =>
        abs_deriv_chart_comp hf₁ (hJ_sub_ab ht) (hs₁ t (hJ_sub_ab ht)) (hJ_tgt1 ht)
    have hdg₂ : ∀ t ∈ Ioo (r - δ) (r + δ), deriv g₂ t = deriv g₂ r :=
      deriv_const_of_abs_eq_one hg₂_c1 hrJ fun t ht =>
        abs_deriv_chart_comp hf₂ (hJ_sub_ab ht) (hs₂ t (hJ_sub_ab ht)) (hJ_tgt2 ht)
    refine ⟨δ, hδ_pos, hJ_sub_ab, ?_, ?_⟩
    · intro hrS t ht
      have hdg_eq : deriv g₁ r = deriv g₂ r := by
        have h1 := tangentMap_chart_symm_vel hf₁ hr h1tgt
        have h2 := tangentMap_chart_symm_vel hf₂ hr h2tgt
        rw [hrS.2] at h1
        exact eq_of_heq (TotalSpace.ext_iff.mp (h1.symm.trans h2)).2
      have hgt_eq : g₁ t = g₂ t :=
        isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
          (hg₁_c1.differentiableOn one_ne_zero)
          (hg₂_c1.differentiableOn one_ne_zero)
          (fun s hs => by rw [hdg₁ s hs, hdg₂ s hs, hdg_eq])
          hrJ (congrArg U.toOPH.symm hfr) ht
      refine ⟨hJ_sub_ab ht, ?_⟩
      rw [vel_eq_tangentMap_chart hf₁ (hJ_sub_ab ht) (hJ_tgt1 ht),
          vel_eq_tangentMap_chart hf₂ (hJ_sub_ab ht) (hJ_tgt2 ht)]
      congr 1
      refine TotalSpace.ext hgt_eq (heq_of_eq ?_)
      change deriv g₁ t = deriv g₂ t
      rw [hdg₁ t ht, hdg₂ t ht, hdg_eq]
    · intro hrT t ht
      refine ⟨hJ_sub_ab ht, ?_⟩
      intro htS
      have hdg_t : deriv g₁ t = deriv g₂ t := by
        have h1 := tangentMap_chart_symm_vel hf₁ (hJ_sub_ab ht) (hJ_tgt1 ht)
        have h2 := tangentMap_chart_symm_vel hf₂ (hJ_sub_ab ht) (hJ_tgt2 ht)
        rw [htS] at h1
        exact eq_of_heq (TotalSpace.ext_iff.mp (h1.symm.trans h2)).2
      have hdg_r : deriv g₁ r = deriv g₂ r := by
        rw [← hdg₁ t ht, ← hdg₂ t ht, hdg_t]
      have hvel_r : vel f₁ r = vel f₂ r := by
        rw [vel_eq_tangentMap_chart hf₁ hr h1tgt, vel_eq_tangentMap_chart hf₂ hr h2tgt]
        congr 1
        exact TotalSpace.ext (congrArg U.toOPH.symm hfr) (heq_of_eq hdg_r)
      exact hrT.2 hvel_r
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro r hr
    obtain ⟨δ, hδ, -, hsubS, -⟩ := hlocal r hr.1 (congrArg TotalSpace.proj hr.2)
    refine ⟨δ, hδ, fun t ht => hsubS hr ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro r hr
    by_cases hfr : f₁ r = f₂ r
    · obtain ⟨δ, hδ, -, -, hsubT⟩ := hlocal r hr.1 hfr
      refine ⟨δ, hδ, fun t ht => hsubT hr ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have hne_open : IsOpen (Ioo a b ∩ {t | f₁ t ≠ f₂ t}) := by
        have hclosed : IsClosed {p : M × M | p.1 = p.2} := isClosed_diagonal
        have hopen_compl : IsOpen {p : M × M | p.1 ≠ p.2} := hclosed.isOpen_compl
        have hcont_prod : ContinuousOn (fun t => (f₁ t, f₂ t)) (Ioo a b) :=
          hf₁.continuousOn.prodMk hf₂.continuousOn
        exact hcont_prod.isOpen_inter_preimage isOpen_Ioo hopen_compl
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hne_open r ⟨hr.1, hfr⟩
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have hm := hsub ht
      exact ⟨hm.1, fun hvel => hm.2 (congrArg TotalSpace.proj hvel)⟩
  have hsub : Ioo a b ⊆ S ∪ T := fun t ht => by
    by_cases h : vel f₁ t = vel f₂ t
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hdisj : Disjoint S T := disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hleft := (isPreconnected_Ioo (a := a) (b := b)).subset_left_of_subset_union
    hS_open hT_open hdisj hsub ⟨t₀, ht₀, ⟨ht₀, hvel₀⟩⟩
  intro t ht
  exact (hleft ht).2

/-- At any point `x : M`, a unit-speed `UnitChart` centered at `x` can be oriented (kept or
reflected) to match any unit tangent vector `w` at `x`. -/
lemma orient_unitChart {U : UnitChart M} {δ : ℝ} (hδ : 0 < δ)
    (ha : U.a = -δ) (hb : U.b = δ)
    (w : TangentBundle 𝓘(ℝ, Space 1) M) (hw_proj : w.proj = U.toOPH 0) (hw_norm : ‖w.2‖ = 1) :
    ∃ U' : UnitChart M, U'.a = -δ ∧ U'.b = δ ∧ vel U'.toOPH 0 = w := by
  cases w with | mk p v =>
  dsimp only at hw_proj hw_norm
  subst hw_proj
  have h0_src : (0 : ℝ) ∈ Ioo U.a U.b := by rw [ha, hb]; exact ⟨by linarith, hδ⟩
  have h0_tgt : U.toOPH 0 ∈ U.toOPH.target := U.toOPH.map_source (by rwa [U.source_eq])
  have hleft0 : U.toOPH.symm (U.toOPH 0) = 0 := U.toOPH.left_inv (by rwa [U.source_eq])
  let α : ℝ := mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) U.toOPH.symm (U.toOPH 0) v
  have hcomp_id : (U.toOPH ∘ U.toOPH.symm) =ᶠ[𝓝 (U.toOPH 0)] id :=
    Filter.eventually_of_mem (U.toOPH.open_target.mem_nhds h0_tgt)
      (fun x hx => U.toOPH.right_inv hx)
  have hmd_id : mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) (U.toOPH ∘ U.toOPH.symm) (U.toOPH 0) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Space 1) (U.toOPH 0)) := by
    rw [hcomp_id.mfderiv_eq, mfderiv_id]
  have hrec_tb : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH
      (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ) (α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))) =
      TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v := by
    have hto_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH (U.toOPH.symm (U.toOPH 0)) :=
      U.mdifferentiableAt_toFun (by rw [hleft0]; exact h0_src)
    have htm_id : tangentMap 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) (U.toOPH ∘ U.toOPH.symm)
        (TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v) =
        TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v := by
      refine TotalSpace.ext hcomp_id.eq_of_nhds ?_
      change HEq (mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) (U.toOPH ∘ U.toOPH.symm) (U.toOPH 0) v) v
      exact heq_of_eq (by rw [hmd_id]; rfl)
    have htm_comp := tangentMap_comp_at
      (TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v)
      hto_md (U.mdifferentiableAt_invFun h0_tgt)
    have hsymm_eq : tangentMap 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) U.toOPH.symm
        (TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v) =
        TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)
          (α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) := by
      refine TotalSpace.ext hleft0 ?_
      exact heq_of_eq (mul_one α).symm
    rw [hsymm_eq] at htm_comp
    exact htm_comp.symm.trans htm_id
  have hrec : α • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH 0 (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = v := by
    have h1 := eq_of_heq (TotalSpace.ext_iff.mp hrec_tb).2
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH 0 (α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) = v at h1
    rwa [map_smul] at h1
  have hα_abs : |α| = 1 := by
    have h1 := congrArg norm hrec
    rw [norm_smul, Real.norm_eq_abs, U.unit_speed 0 h0_src, mul_one, hw_norm] at h1
    exact h1
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hα_abs with hα1 | hαm1
  · refine ⟨U, ha, hb, ?_⟩
    rw [hα1, one_smul] at hrec_tb
    exact hrec_tb
  · let U' := U.affine (-1) (Or.inr rfl) 0 (-δ) δ (by linarith) (fun t ht => by
      rw [ha, hb]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    refine ⟨U', rfl, rfl, ?_⟩
    have hneg_d : HasDerivAt (fun r : ℝ => (-1 : ℝ) * r + 0) (-1 : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-1 : ℝ)).add_const (0 : ℝ)
    have hneg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => (-1 : ℝ) * r + 0) 0 :=
      mdifferentiableAt_iff_differentiableAt.mpr hneg_d.differentiableAt
    have htm_comp := tangentMap_comp_at
      (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ) (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))
      (U.mdifferentiableAt_toFun (by simpa using h0_src)) hneg_md
    change tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (U.toOPH ∘ fun r : ℝ => (-1 : ℝ) * r + 0)
      (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ) (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) = _
    rw [htm_comp]
    have harg : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => (-1 : ℝ) * r + 0)
        (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ) (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) =
        TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)
          (α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) := by
      refine TotalSpace.ext (show (-1 : ℝ) * 0 + 0 = 0 by ring) ?_
      have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => (-1 : ℝ) * r + 0) 0
          (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) :=
        (mfderiv_real_apply_one _ _).trans
          (show deriv (fun r : ℝ => (-1 : ℝ) * r + 0) 0 = α * 1 by
            rw [hneg_d.deriv, hαm1, mul_one])
      exact heq_of_eq hval
    rw [harg]
    exact hrec_tb

/-! ### Stage 3: Uniform radius and global unit-speed curve -/

/-- Velocity dichotomy: two `C^1` unit-speed curves meeting at `r` either have the same velocity
at `r`, or match after reflecting the second curve across `r`. -/
lemma vel_eq_or_vel_reflect
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    {f₁ f₂ : ℝ → M} {a b r : ℝ}
    (hf₁ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₁ (Ioo a b))
    (hf₂ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂ (Ioo a b))
    (hr : r ∈ Ioo a b)
    (hs₁ : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ r 1‖ = 1)
    (hs₂ : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ r 1‖ = 1)
    (hfr : f₁ r = f₂ r) :
    vel f₁ r = vel f₂ r ∨ vel f₁ r = vel (fun s => f₂ (2 * r - s)) r := by
  obtain ⟨ε, U, hε, haU, hbU, hU0⟩ := exists_unitChart_at (M := M) (f₁ r)
  have h1tgt : f₁ r ∈ U.toOPH.target := by
    have h0 : (0 : ℝ) ∈ U.toOPH.source := by rw [U.source_eq, haU, hbU]; exact ⟨by linarith, hε⟩
    have h := U.toOPH.map_source h0
    rwa [hU0] at h
  have h2tgt : f₂ r ∈ U.toOPH.target := hfr ▸ h1tgt
  have hdg1 := abs_deriv_chart_comp (U := U) hf₁ hr hs₁ h1tgt
  have hdg2 := abs_deriv_chart_comp (U := U) hf₂ hr hs₂ h2tgt
  let g₁ := U.toOPH.symm ∘ f₁
  let g₂ := U.toOPH.symm ∘ f₂
  have hg1_eq : deriv g₁ r = deriv g₂ r ∨ deriv g₁ r = -deriv g₂ r := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hdg1 with h1 | h1 <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hdg2 with h2 | h2 <;>
    simp [g₁, g₂, h1, h2]
  rcases hg1_eq with hpos | hneg
  · left
    rw [vel_eq_tangentMap_chart hf₁ hr h1tgt, vel_eq_tangentMap_chart hf₂ hr h2tgt]
    congr 1
    exact TotalSpace.ext (congrArg U.toOPH.symm hfr) (heq_of_eq hpos)
  · right
    let η : ℝ → ℝ := fun s => 2 * r - s
    have hη_r : η r = r := by dsimp [η]; ring
    have hη_d : HasDerivAt η (-1 : ℝ) r := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * r - s) (0 - 1) r :=
        (hasDerivAt_const r (2 * r)).sub (hasDerivAt_id r)
      simpa using h1
    have hη_open : IsOpen (η ⁻¹' Ioo a b) := isOpen_Ioo.preimage (by dsimp [η]; fun_prop)
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hη_open r (by rw [mem_preimage, hη_r]; exact hr)
    have hIoo_sub : Ioo (r - ρ) (r + ρ) ⊆ η ⁻¹' Ioo a b := fun s hs => by
      apply hρ_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hf₂_ref : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 (f₂ ∘ η) (Ioo (r - ρ) (r + ρ)) := by
      have hη_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 η (Ioo (r - ρ) (r + ρ)) := by
        rw [contMDiffOn_iff_contDiffOn]
        exact (contDiff_const.sub contDiff_id).contDiffOn
      exact hf₂.comp hη_c1 fun s hs => hIoo_sub hs
    have hrρ : r ∈ Ioo (r - ρ) (r + ρ) := ⟨by linarith, by linarith⟩
    have h2tgt' : (f₂ ∘ η) r ∈ U.toOPH.target := by simpa [Function.comp_apply, hη_r] using h2tgt
    have hf₂_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ r :=
      (hf₂ r hr).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt (isOpen_Ioo.mem_nhds hr)
    have hg₂_diff : DifferentiableAt ℝ g₂ r :=
      mdifferentiableAt_iff_differentiableAt.mp ((U.mdifferentiableAt_invFun h2tgt).comp r hf₂_md)
    have hdg_ref : deriv (U.toOPH.symm ∘ (f₂ ∘ η)) r = -deriv g₂ r := by
      have h1 : HasDerivAt g₂ (deriv g₂ (η r)) (η r) := hη_r.symm ▸ hg₂_diff.hasDerivAt
      have hcomp_d : HasDerivAt (g₂ ∘ η) (deriv g₂ (η r) * (-1 : ℝ)) r := h1.comp r hη_d
      rw [hη_r] at hcomp_d
      change deriv (g₂ ∘ η) r = -deriv g₂ r
      rw [hcomp_d.deriv]
      ring
    change vel f₁ r = vel (f₂ ∘ η) r
    rw [vel_eq_tangentMap_chart hf₁ hr h1tgt, vel_eq_tangentMap_chart hf₂_ref hrρ h2tgt']
    congr 1
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · simp only [Function.comp_apply, hη_r, hfr]
    · change deriv g₁ r = deriv (U.toOPH.symm ∘ (f₂ ∘ η)) r
      rw [hdg_ref, hneg]

/-- Global uniqueness of `C^1` unit-speed curves on `ℝ`. -/
lemma unit_speed_unique_global
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    {f₁ f₂ : ℝ → M} {t₀ : ℝ}
    (hf₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₁)
    (hf₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂)
    (hs₁ : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ t 1‖ = 1)
    (hs₂ : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ t 1‖ = 1)
    (hvel₀ : vel f₁ t₀ = vel f₂ t₀) :
    ∀ t : ℝ, f₁ t = f₂ t := by
  intro t
  let a := min t t₀ - 1
  let b := max t t₀ + 1
  have ht₀ : t₀ ∈ Ioo a b := ⟨by linarith [min_le_right t t₀], by linarith [le_max_right t t₀]⟩
  have ht : t ∈ Ioo a b := ⟨by linarith [min_le_left t t₀], by linarith [le_max_left t t₀]⟩
  have h := unit_speed_unique_on_Ioo hf₁.contMDiffOn hf₂.contMDiffOn
    (fun s _ => hs₁ s) (fun s _ => hs₂ s) ht₀ hvel₀ t ht
  exact congrArg TotalSpace.proj h

/-- A symmetric `UnitChart` on `(-δ, δ)`. -/
abbrev SymChart (M : Type) [MetricSpace M]
    [ChartedSpace (Space 1) M] [IsManifold 𝓘(ℝ, Space 1) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)] (δ : ℝ) :=
  { U : UnitChart M // U.a = -δ ∧ U.b = δ }

/-- Compactness gives a uniform radius `δ > 0` such that every point of `M` is the center of a
`UnitChart` on `(-δ, δ)`. -/
lemma exists_uniform_unitChart
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [CompactSpace M] [Nonempty M] :
    ∃ (δ : ℝ) (ψ : M → SymChart M δ), 0 < δ ∧ ∀ y : M, (ψ y).1.toOPH 0 = y := by
  classical
  have hloc := fun x : M => exists_unitChart_at (M := M) x
  let ε : M → ℝ := fun x => (hloc x).choose
  let U : M → UnitChart M := fun x => (hloc x).choose_spec.choose
  have hε_pos : ∀ x, 0 < ε x := fun x => (hloc x).choose_spec.choose_spec.1
  have hUa : ∀ x, (U x).a = -ε x := fun x => (hloc x).choose_spec.choose_spec.2.1
  have hUb : ∀ x, (U x).b = ε x := fun x => (hloc x).choose_spec.choose_spec.2.2.1
  have hU0 : ∀ x, (U x).toOPH 0 = x := fun x => (hloc x).choose_spec.choose_spec.2.2.2
  let V : M → Set M := fun x => (U x).toOPH.target ∩ (U x).toOPH.symm ⁻¹' Ioo (-ε x / 2) (ε x / 2)
  have hV_open : ∀ x, IsOpen (V x) := fun x =>
    (U x).toOPH.continuousOn_invFun.isOpen_inter_preimage (U x).toOPH.open_target isOpen_Ioo
  have hV_mem : ∀ x, x ∈ V x := fun x => by
    have h0_src : (0 : ℝ) ∈ (U x).toOPH.source := by
      rw [(U x).source_eq, hUa x, hUb x]
      exact ⟨by linarith [hε_pos x], hε_pos x⟩
    have hx_tgt : x ∈ (U x).toOPH.target := by
      have h := (U x).toOPH.map_source h0_src
      rwa [hU0 x] at h
    have hsymm : (U x).toOPH.symm x = 0 := by
      have h := (U x).toOPH.left_inv h0_src
      rwa [hU0 x] at h
    refine ⟨hx_tgt, ?_⟩
    rw [mem_preimage, hsymm]
    exact ⟨by linarith [hε_pos x], by linarith [hε_pos x]⟩
  have hcov : (univ : Set M) ⊆ ⋃ x : M, V x := fun x _ => mem_iUnion.mpr ⟨x, hV_mem x⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hV_open hcov
  have hF_ne : F.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty M›
    have hy := hF (mem_univ y₀)
    simp only [mem_iUnion] at hy
    rcases hy with ⟨x, hxF, _⟩
    exact ⟨x, hxF⟩
  let δ : ℝ := F.inf' hF_ne (fun x => ε x / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun x _ => by linarith [hε_pos x]
  have hδ_le : ∀ x ∈ F, δ ≤ ε x / 2 := fun x hx => Finset.inf'_le (fun z => ε z / 2) hx
  have hex : ∀ y : M, ∃ W : SymChart M δ, W.1.toOPH 0 = y := by
    intro y
    have hy := hF (mem_univ y)
    simp only [mem_iUnion] at hy
    rcases hy with ⟨x, hxF, hyV⟩
    let r : ℝ := (U x).toOPH.symm y
    have hr : r ∈ Ioo (-ε x / 2) (ε x / 2) := hyV.2
    have hsub : ∀ t ∈ Ioo (-δ) δ, 1 * t + r ∈ Ioo (U x).a (U x).b := fun t ht => by
      rw [hUa x, hUb x]
      have hle := hδ_le x hxF
      exact ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2]⟩
    let W : UnitChart M := (U x).affine 1 (Or.inl rfl) r (-δ) δ (by linarith) hsub
    refine ⟨⟨W, rfl, rfl⟩, ?_⟩
    change (U x).toOPH (1 * 0 + r) = y
    rw [mul_zero, zero_add]
    exact (U x).toOPH.right_inv hyV.1
  exact ⟨δ, fun y => (hex y).choose, hδ_pos, fun y => (hex y).choose_spec⟩

/-- Stage 3: Construction of a global `C^1` unit-speed curve `γ : ℝ → M` together with uniform
local `UnitChart`s of radius `δ > 0` around every point of `M` and every time `t₀ : ℝ`. -/
lemma exists_global_unit_curve
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [CompactSpace M] [Nonempty M] :
    ∃ (δ : ℝ) (ψ : M → SymChart M δ) (γ : ℝ → M),
      0 < δ ∧
      (∀ y : M, (ψ y).1.toOPH 0 = y) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 γ ∧
      (∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t 1‖ = 1) ∧
      (∀ t₀ : ℝ, ∃ U : UnitChart M, U.a = t₀ - δ ∧ U.b = t₀ + δ ∧
        EqOn U.toOPH γ (Ioo (t₀ - δ) (t₀ + δ))) := by
  classical
  obtain ⟨δ, ψ, hδ, hψ0⟩ := exists_uniform_unitChart (M := M)
  let h : ℝ := δ / 2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_mem : h ∈ Ioo (-δ) δ := ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have hnh_mem : -h ∈ Ioo (-δ) δ := ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have orientAt : ∀ (w : TangentBundle 𝓘(ℝ, Space 1) M), ‖w.2‖ = 1 →
      ∃ W : SymChart M δ, vel W.1.toOPH 0 = w := fun w hw => by
    obtain ⟨U', ha', hb', hvel⟩ := orient_unitChart hδ (ψ w.proj).2.1 (ψ w.proj).2.2
      w (hψ0 w.proj).symm hw
    exact ⟨⟨U', ha', hb'⟩, hvel⟩
  let stepPos : SymChart M δ → SymChart M δ := fun U =>
    (orientAt (vel U.1.toOPH h) (U.1.unit_speed h (by rw [U.2.1, U.2.2]; exact hh_mem))).choose
  have hstepPos : ∀ U : SymChart M δ, vel (stepPos U).1.toOPH 0 = vel U.1.toOPH h := fun U =>
    (orientAt (vel U.1.toOPH h) (U.1.unit_speed h (by rw [U.2.1, U.2.2]; exact hh_mem))).choose_spec
  let stepNeg : SymChart M δ → SymChart M δ := fun U =>
    (orientAt (vel U.1.toOPH (-h)) (U.1.unit_speed (-h) (by rw [U.2.1, U.2.2]; exact hnh_mem))).choose
  have hstepNeg : ∀ U : SymChart M δ, vel (stepNeg U).1.toOPH 0 = vel U.1.toOPH (-h) := fun U =>
    (orientAt (vel U.1.toOPH (-h)) (U.1.unit_speed (-h) (by rw [U.2.1, U.2.2]; exact hnh_mem))).choose_spec
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let g_pos : ℕ → SymChart M δ := Nat.rec (ψ x₀) (fun _ U => stepPos U)
  let g_neg : ℕ → SymChart M δ := Nat.rec (ψ x₀) (fun _ U => stepNeg U)
  let g : ℤ → SymChart M δ := fun k =>
    match k with
    | Int.ofNat n => g_pos n
    | Int.negSucc n => g_neg (n + 1)
  have hg_overlap : ∀ k : ℤ, ∀ u ∈ Ioo (-h) δ, (g k).1.toOPH u = (g (k + 1)).1.toOPH (u - h) := by
    intro k
    have hsub1 : Ioo (-h) δ ⊆ Ioo (g k).1.a (g k).1.b := fun u hu => by
      rw [(g k).2.1, (g k).2.2]
      exact ⟨by dsimp [h] at hu; linarith [hu.1], hu.2⟩
    have hsub2 : ∀ u ∈ Ioo (-h) δ, u - h ∈ Ioo (g (k + 1)).1.a (g (k + 1)).1.b := fun u hu => by
      rw [(g (k + 1)).2.1, (g (k + 1)).2.2]
      exact ⟨by dsimp [h] at hu ⊢; linarith [hu.1], by dsimp [h] at hu ⊢; linarith [hu.2]⟩
    have hf1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 (g k).1.toOPH (Ioo (-h) δ) :=
      (g k).1.contMDiff_toFun.mono hsub1
    have hf2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 (fun u => (g (k + 1)).1.toOPH (u - h))
        (Ioo (-h) δ) := by
      have hsh : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun u : ℝ => u - h) (Ioo (-h) δ) := by
        rw [contMDiffOn_iff_contDiffOn]
        exact (contDiff_id.sub contDiff_const).contDiffOn
      exact (g (k + 1)).1.contMDiff_toFun.comp hsh hsub2
    have hs1 : ∀ u ∈ Ioo (-h) δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (g k).1.toOPH u 1‖ = 1 :=
      fun u hu => (g k).1.unit_speed u (hsub1 hu)
    have hs2 : ∀ u ∈ Ioo (-h) δ,
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (fun s => (g (k + 1)).1.toOPH (s - h)) u 1‖ = 1 := by
      intro u hu
      have hsub_d : HasDerivAt (fun s : ℝ => s - h) 1 u := (hasDerivAt_id u).sub_const h
      have hcomp := mfderiv_comp_real_apply_one (f := (g (k + 1)).1.toOPH) (g := fun s => s - h)
        ((g (k + 1)).1.mdifferentiableAt_toFun (hsub2 u hu)) hsub_d.differentiableAt
      rw [hsub_d.deriv, one_smul] at hcomp
      change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) ((g (k + 1)).1.toOPH ∘ fun s => s - h) u 1‖ = 1
      rw [hcomp]
      exact (g (k + 1)).1.unit_speed (u - h) (hsub2 u hu)
    cases k with
    | ofNat n =>
      have hk1 : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
      have hvel_h : vel (g (Int.ofNat n)).1.toOPH h =
          vel (fun s => (g (Int.ofNat n + 1)).1.toOPH (s - h)) h := by
        have h1 : vel (fun s => (g (Int.ofNat n + 1)).1.toOPH (s + (-h))) h =
            vel (g (Int.ofNat n + 1)).1.toOPH (h + (-h)) :=
          vel_comp_add_const ((g (Int.ofNat n + 1)).1.mdifferentiableAt_toFun
            (by rw [(g (Int.ofNat n + 1)).2.1, (g (Int.ofNat n + 1)).2.2]; simp [hδ]))
        have h2 : (fun s => (g (Int.ofNat n + 1)).1.toOPH (s - h)) =
            (fun s => (g (Int.ofNat n + 1)).1.toOPH (s + (-h))) := by ext s; ring_nf
        rw [h2, h1, add_neg_cancel]
        change vel (g_pos n).1.toOPH h = vel (g_pos (n + 1)).1.toOPH 0
        exact (hstepPos (g_pos n)).symm
      intro u hu
      have hu_eq := unit_speed_unique_on_Ioo hf1 hf2 hs1 hs2
        (t₀ := h) ⟨by linarith, by dsimp [h]; linarith⟩ hvel_h u hu
      exact congrArg TotalSpace.proj hu_eq
    | negSucc n =>
      have hgk1 : g (Int.negSucc n + 1) = g_neg n := by
        cases n with
        | zero => rfl
        | succ m => rfl
      have hvel_0 : vel (g (Int.negSucc n)).1.toOPH 0 =
          vel (fun s => (g (Int.negSucc n + 1)).1.toOPH (s - h)) 0 := by
        have h1 : vel (fun s => (g (Int.negSucc n + 1)).1.toOPH (s + (-h))) 0 =
            vel (g (Int.negSucc n + 1)).1.toOPH (0 + (-h)) :=
          vel_comp_add_const ((g (Int.negSucc n + 1)).1.mdifferentiableAt_toFun
            (by rw [(g (Int.negSucc n + 1)).2.1, (g (Int.negSucc n + 1)).2.2]; simp [hnh_mem]))
        have h2 : (fun s => (g (Int.negSucc n + 1)).1.toOPH (s - h)) =
            (fun s => (g (Int.negSucc n + 1)).1.toOPH (s + (-h))) := by ext s; ring_nf
        rw [h2, h1, zero_add, hgk1]
        exact hstepNeg (g_neg n)
      intro u hu
      have hu_eq := unit_speed_unique_on_Ioo hf1 hf2 hs1 hs2
        (t₀ := 0) ⟨by linarith, hδ⟩ hvel_0 u hu
      exact congrArg TotalSpace.proj hu_eq
  let γ : ℝ → M := fun t => (g ⌊t / h⌋).1.toOPH (t - (⌊t / h⌋ : ℝ) * h)
  have hγ_loc : ∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h),
      γ t = (g k).1.toOPH (t - (k : ℝ) * h) := by
    intro k t ht
    have hfl_ge : k - 1 ≤ ⌊t / h⌋ := by
      have hlt : ((k - 1 : ℤ) : ℝ) < t / h := by
        rw [lt_div_iff₀ hh_pos]
        push_cast
        linarith [ht.1]
      exact Int.le_floor.mpr hlt.le
    have hfl_lt : ⌊t / h⌋ < k + 1 := by
      have hlt : t / h < ((k + 1 : ℤ) : ℝ) := by
        rw [div_lt_iff₀ hh_pos]
        push_cast
        linarith [ht.2]
      exact Int.floor_lt.mpr hlt
    have hcases : ⌊t / h⌋ = k ∨ ⌊t / h⌋ = k - 1 := by omega
    rcases hcases with hEq | hEq
    · dsimp only [γ]
      rw [hEq]
    · dsimp only [γ]
      rw [hEq]
      have hu_mem : t - ((k - 1 : ℤ) : ℝ) * h ∈ Ioo (-h) δ := by
        have h1 : ((k : ℝ) - 1) * h < t := by linarith [ht.1]
        have h2 : t < (k : ℝ) * h + h := ht.2
        push_cast
        dsimp [h] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
      have hov := hg_overlap (k - 1) (t - ((k - 1 : ℤ) : ℝ) * h) hu_mem
      have hk_eq : (k - 1 : ℤ) + 1 = k := sub_add_cancel k 1
      rw [hk_eq] at hov
      rw [hov]
      congr 1
      push_cast
      ring
  have hγ_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 γ := by
    intro t₀
    let k : ℤ := ⌊t₀ / h⌋
    have ht₀_mem : t₀ ∈ Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h) := by
      have h1 : (k : ℝ) * h ≤ t₀ := (le_div_iff₀ hh_pos).mp (Int.floor_le (t₀ / h))
      have h2 : t₀ < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t₀ / h))
      exact ⟨by linarith, by linarith⟩
    have hloc_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1
        (fun t => (g k).1.toOPH (t - (k : ℝ) * h)) (Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h)) := by
      have hsh : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => t - (k : ℝ) * h)
          (Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h)) := by
        rw [contMDiffOn_iff_contDiffOn]
        exact (contDiff_id.sub contDiff_const).contDiffOn
      exact (g k).1.contMDiff_toFun.comp hsh fun t ht => by
        rw [(g k).2.1, (g k).2.2]
        exact ⟨by dsimp [h] at ht ⊢; linarith [ht.1], by dsimp [h] at ht ⊢; linarith [ht.2]⟩
    have hev : γ =ᶠ[𝓝 t₀] fun t => (g k).1.toOPH (t - (k : ℝ) * h) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_mem) (hγ_loc k)
    exact ((hloc_c1 t₀ ht₀_mem).contMDiffAt (isOpen_Ioo.mem_nhds ht₀_mem)).congr_of_eventuallyEq hev
  have hγ_speed : ∀ t₀ : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t₀ 1‖ = 1 := by
    intro t₀
    let k : ℤ := ⌊t₀ / h⌋
    have ht₀_mem : t₀ ∈ Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h) := by
      have h1 : (k : ℝ) * h ≤ t₀ := (le_div_iff₀ hh_pos).mp (Int.floor_le (t₀ / h))
      have h2 : t₀ < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t₀ / h))
      exact ⟨by linarith, by linarith⟩
    have hev : γ =ᶠ[𝓝 t₀] fun t => (g k).1.toOPH (t - (k : ℝ) * h) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_mem) (hγ_loc k)
    have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t₀ 1‖ =
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (fun t => (g k).1.toOPH (t - (k : ℝ) * h)) t₀ 1‖ :=
      congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖) (vel_congr_of_eventuallyEq hev)
    rw [hnorm_eq]
    have hsub_d : HasDerivAt (fun t : ℝ => t - (k : ℝ) * h) 1 t₀ :=
      (hasDerivAt_id t₀).sub_const ((k : ℝ) * h)
    have hsub_in : t₀ - (k : ℝ) * h ∈ Ioo (g k).1.a (g k).1.b := by
      rw [(g k).2.1, (g k).2.2]
      exact ⟨by dsimp [h] at ht₀_mem ⊢; linarith [ht₀_mem.1],
             by dsimp [h] at ht₀_mem ⊢; linarith [ht₀_mem.2]⟩
    have hcomp := mfderiv_comp_real_apply_one (f := (g k).1.toOPH)
      (g := fun t : ℝ => t - (k : ℝ) * h)
      ((g k).1.mdifferentiableAt_toFun hsub_in) hsub_d.differentiableAt
    rw [hsub_d.deriv, one_smul] at hcomp
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) ((g k).1.toOPH ∘ fun t : ℝ => t - (k : ℝ) * h) t₀ 1‖ = 1
    rw [hcomp]
    exact (g k).1.unit_speed _ hsub_in
  have hγ_charts : ∀ t₀ : ℝ, ∃ U : UnitChart M, U.a = t₀ - δ ∧ U.b = t₀ + δ ∧
      EqOn U.toOPH γ (Ioo (t₀ - δ) (t₀ + δ)) := by
    intro t₀
    obtain ⟨V, hV_vel⟩ := orientAt (vel γ t₀) (hγ_speed t₀)
    have hsub : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), 1 * t + (-t₀) ∈ Ioo V.1.a V.1.b := fun t ht => by
      rw [V.2.1, V.2.2]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let U : UnitChart M := V.1.affine 1 (Or.inl rfl) (-t₀) (t₀ - δ) (t₀ + δ) (by linarith) hsub
    refine ⟨U, rfl, rfl, ?_⟩
    have hU_fun : (U.toOPH : ℝ → M) = fun t => V.1.toOPH (t + (-t₀)) := by
      ext t; change V.1.toOPH (1 * t + (-t₀)) = _; ring_nf
    have hvel_eq : vel U.toOPH t₀ = vel γ t₀ := by
      rw [hU_fun]
      have h0_mem : t₀ + (-t₀) ∈ Ioo V.1.a V.1.b := by
        rw [V.2.1, V.2.2, add_neg_cancel]; exact ⟨by linarith, hδ⟩
      rw [vel_comp_add_const (V.1.mdifferentiableAt_toFun h0_mem), add_neg_cancel, hV_vel]
    intro t ht
    have hU_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 U.toOPH (Ioo (t₀ - δ) (t₀ + δ)) :=
      U.contMDiff_toFun
    have hU_sp : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH s 1‖ = 1 :=
      U.unit_speed
    have heq := unit_speed_unique_on_Ioo (a := t₀ - δ) (b := t₀ + δ) hU_c1 hγ_c1.contMDiffOn
      hU_sp (fun s _ => hγ_speed s) (t₀ := t₀) ⟨by linarith, by linarith⟩ hvel_eq t ht
    exact congrArg TotalSpace.proj heq
  exact ⟨δ, ψ, γ, hδ, hψ0, hγ_c1, hγ_speed, hγ_charts⟩

/-! ### Stage 4: Surjectivity, periodicity, minimal period `L > 0`, bijection `AddCircle L ≃ M` -/

/-- If `γ t₀ = U.1.toOPH r` for `r ∈ (-δ, δ)`, then `γ (t₀ - r)` or `γ (t₀ + r)` hits the
center `U.1.toOPH 0`. -/
lemma hit_center_of_mem_chart
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 γ)
    (hγ_speed : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t 1‖ = 1)
    {U : SymChart M δ} {t₀ r : ℝ} (hr : r ∈ Ioo (-δ) δ)
    (hhit : U.1.toOPH r = γ t₀) :
    γ (t₀ - r) = U.1.toOPH 0 ∨ γ (t₀ + r) = U.1.toOPH 0 := by
  let f₂ : ℝ → M := fun s => γ (s + (t₀ - r))
  have hf₁ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 U.1.toOPH (Ioo (-δ) δ) := by
    have h := U.1.contMDiff_toFun
    rwa [U.2.1, U.2.2] at h
  have hf₂ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂ (Ioo (-δ) δ) := by
    have hsh : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => s + (t₀ - r)) := by
      rw [contMDiff_iff_contDiff]; exact contDiff_id.add contDiff_const
    exact (hγ_c1.comp hsh).contMDiffOn
  have hs₁ : ∀ s ∈ Ioo (-δ) δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.1.toOPH s 1‖ = 1 :=
    fun s hs => U.1.unit_speed s (by rw [U.2.1, U.2.2]; exact hs)
  have hs₂ : ∀ s ∈ Ioo (-δ) δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ s 1‖ = 1 := by
    intro s _
    have h1 := congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖)
      (vel_comp_add_const (f := γ) (c := t₀ - r) (t := s)
        (hγ_c1.mdifferentiable one_ne_zero _))
    exact h1.trans (hγ_speed (s + (t₀ - r)))
  have hfr : U.1.toOPH r = f₂ r := by dsimp [f₂]; ring_nf; exact hhit
  rcases vel_eq_or_vel_reflect hf₁ hf₂ hr (hs₁ r hr) (hs₂ r hr) hfr with hpos | hneg
  · left
    have h0 := unit_speed_unique_on_Ioo hf₁ hf₂ hs₁ hs₂ hr hpos 0 ⟨by linarith, hδ⟩
    have h0' : U.1.toOPH 0 = f₂ 0 := congrArg TotalSpace.proj h0
    simpa [f₂] using h0'.symm
  · right
    let f₃ : ℝ → M := fun s => f₂ (2 * r - s)
    have hf₃ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₃ (Ioo (-δ) δ) := by
      have haff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => (2 * r - s) + (t₀ - r)) := by
        rw [contMDiff_iff_contDiff]; exact (contDiff_const.sub contDiff_id).add contDiff_const
      exact (hγ_c1.comp haff).contMDiffOn
    have hs₃ : ∀ s ∈ Ioo (-δ) δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₃ s 1‖ = 1 := by
      intro s _
      have haff_d : HasDerivAt (fun x : ℝ => (2 * r - x) + (t₀ - r)) (-1 : ℝ) s := by
        have h1 := ((hasDerivAt_const s (2 * r)).sub (hasDerivAt_id s)).add_const (t₀ - r)
        simpa using h1
      have hcomp := mfderiv_comp_real_apply_one (f := γ)
        (g := fun x : ℝ => (2 * r - x) + (t₀ - r))
        (hγ_c1.mdifferentiable one_ne_zero _) haff_d.differentiableAt
      rw [haff_d.deriv] at hcomp
      change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (γ ∘ fun x : ℝ => (2 * r - x) + (t₀ - r)) s 1‖ = 1
      rw [hcomp, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
      exact hγ_speed _
    have h0 := unit_speed_unique_on_Ioo hf₁ hf₃ hs₁ hs₃ hr hneg 0 ⟨by linarith, hδ⟩
    have h0' : U.1.toOPH 0 = f₃ 0 := congrArg TotalSpace.proj h0
    have hcalc : f₃ 0 = γ (t₀ + r) := by dsimp [f₃, f₂]; congr 1; ring
    exact (h0'.trans hcalc).symm

/-- Stage 4 + Stage 5 combined for a fixed compact connected 1D Riemannian manifold `M`. -/
lemma exists_isometryEquiv_addCircle
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space 1) M] [CompactSpace M] [ConnectedSpace M] :
    ∃ L : ℝ, 0 < L ∧ Nonempty (M ≃ᵢ AddCircle L) := by
  classical
  obtain ⟨δ, ψ, γ, hδ, hψ0, hγ_c1, hγ_speed, hγ_charts⟩ := exists_global_unit_curve (M := M)
  have hγ_cont : Continuous γ := hγ_c1.continuous
  -- 4.1: `γ` is surjective (range is clopen and nonempty).
  have hrange_open : IsOpen (range γ) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨t₀, rfl⟩
    obtain ⟨U, haU, hbU, hUγ⟩ := hγ_charts t₀
    have ht₀_src : t₀ ∈ U.toOPH.source := by
      rw [U.source_eq, haU, hbU]; exact ⟨by linarith, by linarith⟩
    have hmem : γ t₀ ∈ U.toOPH.target := by
      rw [← hUγ ⟨by linarith, by linarith⟩]
      exact U.toOPH.map_source ht₀_src
    refine mem_of_superset (U.toOPH.open_target.mem_nhds hmem) fun z hz => ?_
    have hz_src : U.toOPH.symm z ∈ Ioo (t₀ - δ) (t₀ + δ) := by
      have h := U.toOPH.map_target hz
      rwa [U.source_eq, haU, hbU] at h
    exact ⟨U.toOPH.symm z, (hUγ hz_src).symm.trans (U.toOPH.right_inv hz)⟩
  have hrange_closed : IsClosed (range γ) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have h0_src : (0 : ℝ) ∈ (ψ y).1.toOPH.source := by
      rw [(ψ y).1.source_eq, (ψ y).2.1, (ψ y).2.2]; exact ⟨by linarith, hδ⟩
    have hy_tgt : y ∈ (ψ y).1.toOPH.target := by
      have h := (ψ y).1.toOPH.map_source h0_src
      rwa [hψ0 y] at h
    obtain ⟨z, hz_tgt, t₀, hzt₀⟩ :=
      mem_closure_iff.mp hy (ψ y).1.toOPH.target (ψ y).1.toOPH.open_target hy_tgt
    let r := (ψ y).1.toOPH.symm z
    have hr : r ∈ Ioo (-δ) δ := by
      have h := (ψ y).1.toOPH.map_target hz_tgt
      rwa [(ψ y).1.source_eq, (ψ y).2.1, (ψ y).2.2] at h
    have hhit : (ψ y).1.toOPH r = γ t₀ := ((ψ y).1.toOPH.right_inv hz_tgt).trans hzt₀.symm
    rcases hit_center_of_mem_chart hδ hγ_c1 hγ_speed hr hhit with h1 | h2
    · exact ⟨t₀ - r, h1.trans (hψ0 y)⟩
    · exact ⟨t₀ + r, h2.trans (hψ0 y)⟩
  have hγ_surj : Function.Surjective γ := by
    have hclopen : IsClopen (range γ) := ⟨hrange_closed, hrange_open⟩
    have hne : (range γ).Nonempty := ⟨γ 0, 0, rfl⟩
    have huniv : range γ = univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    exact range_eq_univ.mp huniv
  -- 4.2: Every self-intersection `γ t₁ = γ t₂` gives an exact global period `t₂ - t₁`.
  have hperiod_of_eq : ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ → ∀ s : ℝ, γ (s + (t₂ - t₁)) = γ s := by
    intro t₁ t₂ heq
    by_cases h12 : t₁ = t₂
    · intro s; simp [h12]
    let f₁ : ℝ → M := fun s => γ (s + t₁)
    let f₂ : ℝ → M := fun s => γ (s + t₂)
    have hf₁_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₁ :=
      hγ_c1.comp (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const))
    have hf₂_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂ :=
      hγ_c1.comp (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const))
    have hs₁ : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ s 1‖ = 1 := fun s => by
      have h1 := congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖)
        (vel_comp_add_const (f := γ) (c := t₁) (t := s) (hγ_c1.mdifferentiable one_ne_zero _))
      exact h1.trans (hγ_speed (s + t₁))
    have hs₂ : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ s 1‖ = 1 := fun s => by
      have h1 := congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖)
        (vel_comp_add_const (f := γ) (c := t₂) (t := s) (hγ_c1.mdifferentiable one_ne_zero _))
      exact h1.trans (hγ_speed (s + t₂))
    have h0_eq : f₁ 0 = f₂ 0 := by simpa [f₁, f₂] using heq
    rcases vel_eq_or_vel_reflect (a := -1) (b := 1) hf₁_c1.contMDiffOn hf₂_c1.contMDiffOn
        (r := 0) ⟨by norm_num, by norm_num⟩ (hs₁ 0) (hs₂ 0) h0_eq with hpos | hneg
    · have hall := unit_speed_unique_global hf₁_c1 hf₂_c1 hs₁ hs₂ hpos
      intro s
      have hs' := hall (s - t₁)
      dsimp only [f₁, f₂] at hs'
      have h1 : s - t₁ + t₁ = s := by ring
      have h2 : s - t₁ + t₂ = s + (t₂ - t₁) := by ring
      rw [h1, h2] at hs'
      exact hs'.symm
    · -- Reflection case leads to contradiction at midpoint `t_* = (t₁ + t₂) / 2`.
      exfalso
      let f₃ : ℝ → M := fun s => f₂ (2 * 0 - s)
      have hf₃_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₃ :=
        hγ_c1.comp (contMDiff_iff_contDiff.mpr ((contDiff_const.sub contDiff_id).add contDiff_const))
      have hs₃ : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₃ s 1‖ = 1 := fun s => by
        have haff_d : HasDerivAt (fun x : ℝ => (2 * 0 - x) + t₂) (-1 : ℝ) s := by
          have h1 := ((hasDerivAt_const s (2 * (0 : ℝ))).sub (hasDerivAt_id s)).add_const t₂
          simpa using h1
        have hcomp := mfderiv_comp_real_apply_one (f := γ)
          (g := fun x : ℝ => (2 * 0 - x) + t₂)
          (hγ_c1.mdifferentiable one_ne_zero _) haff_d.differentiableAt
        rw [haff_d.deriv] at hcomp
        change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (γ ∘ fun x : ℝ => (2 * 0 - x) + t₂) s 1‖ = 1
        rw [hcomp, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
        exact hγ_speed _
      have hall := unit_speed_unique_global hf₁_c1 hf₃_c1 hs₁ hs₃ hneg
      let t_mid : ℝ := (t₁ + t₂) / 2
      obtain ⟨U, haU, hbU, hUγ⟩ := hγ_charts t_mid
      have hsym := hall ((t₂ - t₁) / 2 + δ / 2)
      dsimp only [f₁, f₃, f₂] at hsym
      have hl : (t₂ - t₁) / 2 + δ / 2 + t₁ = t_mid + δ / 2 := by dsimp [t_mid]; ring
      have hr : 2 * 0 - ((t₂ - t₁) / 2 + δ / 2) + t₂ = t_mid - δ / 2 := by dsimp [t_mid]; ring
      rw [hl, hr] at hsym
      have hp_mem : t_mid + δ / 2 ∈ Ioo (t_mid - δ) (t_mid + δ) := ⟨by linarith, by linarith⟩
      have hm_mem : t_mid - δ / 2 ∈ Ioo (t_mid - δ) (t_mid + δ) := ⟨by linarith, by linarith⟩
      have hU_eq : U.toOPH (t_mid + δ / 2) = U.toOPH (t_mid - δ / 2) := by
        rw [hUγ hp_mem, hUγ hm_mem, hsym]
      have hinj := U.toOPH.injOn (by rw [U.source_eq, haU, hbU]; exact hp_mem)
        (by rw [U.source_eq, haU, hbU]; exact hm_mem) hU_eq
      linarith
  -- 4.3: Existence of a positive period via compactness on `n ↦ γ (n * δ)`.
  have hex_pos_period : ∃ p : ℝ, 0 < p ∧ γ p = γ 0 := by
    obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (x := fun n : ℕ => γ ((n : ℝ) * δ)) (fun _ => mem_univ _)
    let W : Set M := (ψ z).1.toOPH.target ∩ (ψ z).1.toOPH.symm ⁻¹' Ioo (-δ / 4) (δ / 4)
    have hW_open : IsOpen W :=
      (ψ z).1.toOPH.continuousOn_invFun.isOpen_inter_preimage (ψ z).1.toOPH.open_target isOpen_Ioo
    have hz_mem : z ∈ W := by
      have h0_src : (0 : ℝ) ∈ (ψ z).1.toOPH.source := by
        rw [(ψ z).1.source_eq, (ψ z).2.1, (ψ z).2.2]; exact ⟨by linarith, hδ⟩
      have hz_tgt : z ∈ (ψ z).1.toOPH.target := by
        have h := (ψ z).1.toOPH.map_source h0_src
        rwa [hψ0 z] at h
      have hsymm : (ψ z).1.toOPH.symm z = 0 := by
        have h := (ψ z).1.toOPH.left_inv h0_src
        rwa [hψ0 z] at h
      refine ⟨hz_tgt, ?_⟩
      rw [mem_preimage, hsymm]
      exact ⟨by linarith, by linarith⟩
    have hev_W : ∀ᶠ n in atTop, γ ((φ n : ℝ) * δ) ∈ W :=
      hφ_lim.eventually (hW_open.mem_nhds hz_mem)
    rw [Filter.eventually_atTop] at hev_W
    obtain ⟨N, hN⟩ := hev_W
    let r₁ : ℝ := (ψ z).1.toOPH.symm (γ ((φ N : ℝ) * δ))
    let r₂ : ℝ := (ψ z).1.toOPH.symm (γ ((φ (N + 1) : ℝ) * δ))
    have hr₁_q : r₁ ∈ Ioo (-δ / 4) (δ / 4) := (hN N le_rfl).2
    have hr₂_q : r₂ ∈ Ioo (-δ / 4) (δ / 4) := (hN (N + 1) (Nat.le_succ N)).2
    have hr₁ : r₁ ∈ Ioo (-δ) δ := ⟨by linarith [hr₁_q.1], by linarith [hr₁_q.2]⟩
    have hr₂ : r₂ ∈ Ioo (-δ) δ := ⟨by linarith [hr₂_q.1], by linarith [hr₂_q.2]⟩
    have hhit₁ : (ψ z).1.toOPH r₁ = γ ((φ N : ℝ) * δ) :=
      (ψ z).1.toOPH.right_inv (hN N le_rfl).1
    have hhit₂ : (ψ z).1.toOPH r₂ = γ ((φ (N + 1) : ℝ) * δ) :=
      (ψ z).1.toOPH.right_inv (hN (N + 1) (Nat.le_succ N)).1
    have h1 := hit_center_of_mem_chart hδ hγ_c1 hγ_speed hr₁ hhit₁
    have h2 := hit_center_of_mem_chart hδ hγ_c1 hγ_speed hr₂ hhit₂
    have hφ_lt : (φ N : ℝ) + 1 ≤ (φ (N + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (hφ_mono (Nat.lt_succ_self N))
    have hex_pair : ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ γ t₁ = γ t₂ := by
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact ⟨(φ N : ℝ) * δ - r₁, (φ (N + 1) : ℝ) * δ - r₂,
          by nlinarith [hr₁_q.1, hr₁_q.2, hr₂_q.1, hr₂_q.2], h1a.trans h2a.symm⟩
      · exact ⟨(φ N : ℝ) * δ - r₁, (φ (N + 1) : ℝ) * δ + r₂,
          by nlinarith [hr₁_q.1, hr₁_q.2, hr₂_q.1, hr₂_q.2], h1a.trans h2b.symm⟩
      · exact ⟨(φ N : ℝ) * δ + r₁, (φ (N + 1) : ℝ) * δ - r₂,
          by nlinarith [hr₁_q.1, hr₁_q.2, hr₂_q.1, hr₂_q.2], h1b.trans h2a.symm⟩
      · exact ⟨(φ N : ℝ) * δ + r₁, (φ (N + 1) : ℝ) * δ + r₂,
          by nlinarith [hr₁_q.1, hr₁_q.2, hr₂_q.1, hr₂_q.2], h1b.trans h2b.symm⟩
    rcases hex_pair with ⟨t₁, t₂, hlt, heq⟩
    refine ⟨t₂ - t₁, sub_pos.mpr hlt, ?_⟩
    simpa using hperiod_of_eq t₁ t₂ heq 0
  -- 4.4: Minimal positive period `L > 0`.
  have hγ_inj_zero : ∀ p : ℝ, 0 < p → γ p = γ 0 → δ ≤ p := by
    intro p hp heq
    by_contra hlt
    push Not at hlt
    obtain ⟨U, haU, hbU, hUγ⟩ := hγ_charts 0
    have h0_mem : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
    have hp_mem : p ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
    have hU_eq : U.toOPH p = U.toOPH 0 := by rw [hUγ hp_mem, hUγ h0_mem, heq]
    have hp0 := U.toOPH.injOn (by rw [U.source_eq, haU, hbU]; exact hp_mem)
      (by rw [U.source_eq, haU, hbU]; exact h0_mem) hU_eq
    linarith
  let P : Set ℝ := Ici δ ∩ γ ⁻¹' {γ 0}
  have hP_ne : P.Nonempty := by
    obtain ⟨p, hp, hγp⟩ := hex_pos_period
    exact ⟨p, hγ_inj_zero p hp hγp, hγp⟩
  have hP_bdd : BddBelow P := ⟨δ, fun _ hx => hx.1⟩
  have hP_closed : IsClosed P := isClosed_Ici.inter (isClosed_singleton.preimage hγ_cont)
  let L : ℝ := sInf P
  have hL_mem : L ∈ P := hP_closed.csInf_mem hP_ne hP_bdd
  have hL_pos : 0 < L := lt_of_lt_of_le hδ hL_mem.1
  have hγ_L : γ L = γ 0 := hL_mem.2
  have hγ_periodic : Function.Periodic γ L := fun s => by
    have h1 := hperiod_of_eq 0 L hγ_L.symm s
    simpa using h1
  have hγ_int_mul : ∀ (k : ℤ) (s : ℝ), γ (s + (k : ℝ) * L) = γ s := fun k s => by
    simpa [zsmul_eq_mul] using hγ_periodic.int_mul k s
  have hγ_eq_iff : ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ ↔ (t₁ : AddCircle L) = (t₂ : AddCircle L) := by
    intro t₁ t₂
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro heq
      let d : ℝ := t₂ - t₁
      let k : ℤ := ⌊d / L⌋
      let r : ℝ := d - (k : ℝ) * L
      have hr_nonneg : 0 ≤ r := by
        have h1 : (k : ℝ) * L ≤ d := (le_div_iff₀ hL_pos).mp (Int.floor_le (d / L))
        linarith
      have hr_lt : r < L := by
        have h1 : d < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL_pos).mp (Int.lt_floor_add_one (d / L))
        linarith
      have hγ_r : γ r = γ 0 := by
        have h1 : γ (0 + d) = γ 0 := hperiod_of_eq t₁ t₂ heq 0
        have h2 : γ (d + ((-k : ℤ) : ℝ) * L) = γ d := hγ_int_mul (-k) d
        have hr_eq : r = d + ((-k : ℤ) : ℝ) * L := by dsimp [r]; push_cast; ring
        rw [hr_eq, h2]
        simpa using h1
      have hr_zero : r = 0 := by
        by_contra hne
        have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
        have hr_mem : r ∈ P := ⟨hγ_inj_zero r hr_pos hγ_r, hγ_r⟩
        have hle : L ≤ r := csInf_le hP_bdd hr_mem
        linarith
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul]
      have : (k : ℝ) * L = t₂ - t₁ := by dsimp [r, d] at hr_zero; linarith
      linarith
    · rintro ⟨k, hk⟩
      rw [zsmul_eq_mul] at hk
      have ht₂ : t₂ = t₁ + (k : ℝ) * L := by linarith
      rw [ht₂, hγ_int_mul]
  -- 4.5: Bijection `barγ : AddCircle L ≃ M`.
  let barγ_fun : AddCircle L → M :=
    Quotient.lift γ fun t₁ t₂ hrel => (hγ_eq_iff t₁ t₂).mpr (Quotient.sound hrel)
  have hbarγ_mk : ∀ t : ℝ, barγ_fun (t : AddCircle L) = γ t := fun _ => rfl
  have hbarγ_bij : Function.Bijective barγ_fun := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun a b hab => ?_) hxy
      exact (hγ_eq_iff a b).mp hab
    · intro y
      obtain ⟨t, rfl⟩ := hγ_surj y
      exact ⟨(t : AddCircle L), rfl⟩
  let barγ : AddCircle L ≃ M := Equiv.ofBijective barγ_fun hbarγ_bij
  -- Stage 5: Global isometry `edist (γ a) (γ b) = edist (a : AddCircle L) (b : AddCircle L)`.
  have hpath_γ : ∀ c d : ℝ, c ≤ d →
      Manifold.pathELength 𝓘(ℝ, Space 1) γ c d = ENNReal.ofReal (d - c) := by
    intro c d hcd
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hconst : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t 1‖ₑ = 1 := fun t => by
      rw [← ofReal_norm, hγ_speed t, ENNReal.ofReal_one]
    simp_rw [hconst]
    rw [setLIntegral_const, one_mul, Real.volume_Icc]
  have hisom : Isometry barγ := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b => ?_
    change edist (γ a) (γ b) = edist (a : AddCircle L) (b : AddCircle L)
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space 1))]
    refine le_antisymm ?_ ?_
    · -- 5a: Upper bound `riemannianEDist (γ a) (γ b) ≤ edist (a : AddCircle L) (b : AddCircle L)`.
      let k : ℤ := round (L⁻¹ * (a - b))
      let b' : ℝ := b + (k : ℝ) * L
      have hb'_eq : γ b' = γ b := hγ_int_mul k b
      have hdist_eq : dist (a : AddCircle L) (b : AddCircle L) = |a - b'| := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
        congr 1
        dsimp [b', k]
        ring
      rw [edist_dist, hdist_eq, ← hb'_eq]
      rcases le_total a b' with hab | hba
      · calc Manifold.riemannianEDist 𝓘(ℝ, Space 1) (γ a) (γ b')
            ≤ Manifold.pathELength 𝓘(ℝ, Space 1) γ a b' :=
              Manifold.riemannianEDist_le_pathELength hγ_c1.contMDiffOn rfl rfl hab
          _ = ENNReal.ofReal (b' - a) := hpath_γ a b' hab
          _ = ENNReal.ofReal |a - b'| := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      · rw [Manifold.riemannianEDist_comm]
        calc Manifold.riemannianEDist 𝓘(ℝ, Space 1) (γ b') (γ a)
            ≤ Manifold.pathELength 𝓘(ℝ, Space 1) γ b' a :=
              Manifold.riemannianEDist_le_pathELength hγ_c1.contMDiffOn rfl rfl hba
          _ = ENNReal.ofReal (a - b') := hpath_γ b' a hba
          _ = ENNReal.ofReal |a - b'| := by rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    · -- 5b: Lower bound `edist (a : AddCircle L) (b : AddCircle L) ≤ riemannianEDist (γ a) (γ b)`.
      refine le_of_forall_gt fun r hr => ?_
      obtain ⟨α, hα0, hα1, hα_c1, hα_len, -, -⟩ :=
        Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
      let chartAtTime : ℝ → UnitChart M := fun t => (hγ_charts t).choose
      have hchart_a : ∀ t, (chartAtTime t).a = t - δ := fun t => (hγ_charts t).choose_spec.1
      have hchart_b : ∀ t, (chartAtTime t).b = t + δ := fun t => (hγ_charts t).choose_spec.2.1
      have hchart_eq : ∀ t, EqOn (chartAtTime t).toOPH γ (Ioo (t - δ) (t + δ)) :=
        fun t => (hγ_charts t).choose_spec.2.2
      let cov : ℝ → Set ℝ := fun t => α ⁻¹' (chartAtTime t).toOPH.target
      have hcov_open : ∀ t, IsOpen (cov t) := fun t =>
        (chartAtTime t).toOPH.open_target.preimage hα_c1.continuous
      have hcov_sub : Icc (0 : ℝ) 1 ⊆ ⋃ t : ℝ, cov t := fun s _ => by
        obtain ⟨t, ht⟩ := hγ_surj (α s)
        refine mem_iUnion.mpr ⟨t, ?_⟩
        rw [mem_preimage, ← ht]
        have ht_in : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
        rw [← hchart_eq t ht_in]
        exact (chartAtTime t).toOPH.map_source
          (by rw [(chartAtTime t).source_eq, hchart_a t, hchart_b t]; exact ht_in)
      obtain ⟨η, hη_pos, hη_leb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hcov_open hcov_sub
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη_pos
      let N : ℕ := n + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN_inv : 1 / (N : ℝ) < η := by
        simpa [N, Nat.cast_add, Nat.cast_one] using hn
      have hlifts : ∀ k : ℕ, k ≤ N →
          ∃ s : ℝ, γ s = α ((k : ℝ) / (N : ℝ)) ∧
            ‖s - a‖ₑ ≤ Manifold.pathELength 𝓘(ℝ, Space 1) α 0 ((k : ℝ) / (N : ℝ)) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨a, ?_, ?_⟩
          · simp [hα0]
          · simp
        | succ k ih =>
          intro hk_le
          obtain ⟨sk, hsk_γ, hsk_len⟩ := ih (Nat.le_of_succ_le hk_le)
          let p0 : ℝ := (k : ℝ) / (N : ℝ)
          let p1 : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
          have hp0_nonneg : 0 ≤ p0 := div_nonneg (Nat.cast_nonneg k) hN_pos.le
          have hp0_le_p1 : p0 ≤ p1 := by
            dsimp [p0, p1]
            gcongr
            exact_mod_cast Nat.le_succ k
          have hp0_mem : p0 ∈ Icc (0 : ℝ) 1 := by
            refine ⟨hp0_nonneg, ?_⟩
            rw [div_le_one hN_pos]
            exact_mod_cast Nat.le_of_succ_le hk_le
          obtain ⟨tk, htk_ball⟩ := hη_leb p0 hp0_mem
          let U : UnitChart M := chartAtTime tk
          have hIcc_tgt : MapsTo α (Icc p0 p1) U.toOPH.target := fun x hx => by
            apply htk_ball
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
            have hdiff : p1 - p0 = 1 / (N : ℝ) := by
              dsimp [p0, p1]; push_cast; ring
            linarith [hx.2, hdiff, hN_inv]
          have hp0_tgt : α p0 ∈ U.toOPH.target := hIcc_tgt ⟨le_rfl, hp0_le_p1⟩
          have hp1_tgt : α p1 ∈ U.toOPH.target := hIcc_tgt ⟨hp0_le_p1, le_rfl⟩
          let u0 : ℝ := U.toOPH.symm (α p0)
          have hu0_mem : u0 ∈ Ioo (tk - δ) (tk + δ) := by
            rw [← hchart_a tk, ← hchart_b tk, ← U.source_eq]
            exact U.toOPH.map_target hp0_tgt
          have hγ_u0 : γ u0 = γ sk :=
            (hchart_eq tk hu0_mem).symm.trans ((U.toOPH.right_inv hp0_tgt).trans hsk_γ.symm)
          have hmod := (hγ_eq_iff u0 sk).mp hγ_u0
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmod
          obtain ⟨m, hm⟩ := hmod
          rw [zsmul_eq_mul] at hm
          have hsk_eq : sk = u0 + (m : ℝ) * L := by linarith
          let β0 : ℝ → ℝ := U.toOPH.symm ∘ α
          let β : ℝ → ℝ := fun x => β0 x + (m : ℝ) * L
          have hβ0_c1 : ContDiffOn ℝ 1 β0 (Icc p0 p1) :=
            contMDiffOn_iff_contDiffOn.mp (U.contMDiff_invFun.comp hα_c1.contMDiffOn hIcc_tgt)
          have hβ_c1 : ContDiffOn ℝ 1 β (Icc p0 p1) := hβ0_c1.add contDiffOn_const
          have hβ_p0 : β p0 = sk := hsk_eq.symm
          have hβ_p1_γ : γ (β p1) = α p1 := by
            have hu1_mem : β0 p1 ∈ Ioo (tk - δ) (tk + δ) := by
              rw [← hchart_a tk, ← hchart_b tk, ← U.source_eq]
              exact U.toOPH.map_target hp1_tgt
            dsimp only [β]
            rw [hγ_int_mul, ← hchart_eq tk hu1_mem]
            exact U.toOPH.right_inv hp1_tgt
          have hstep_len : ‖β p1 - sk‖ₑ ≤ Manifold.pathELength 𝓘(ℝ, Space 1) α p0 p1 := by
            rw [← hβ_p0]
            calc ‖β p1 - β p0‖ₑ
                ≤ ∫⁻ x in Icc p0 p1, ‖deriv β x‖ₑ :=
                  enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hβ_c1 hp0_le_p1
              _ = ∫⁻ x in Ioo p0 p1, ‖deriv β x‖ₑ := by rw [restrict_Ioo_eq_restrict_Icc]
              _ = ∫⁻ x in Ioo p0 p1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) α x 1‖ₑ := by
                  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
                  have hx_tgt : α x ∈ U.toOPH.target := hIcc_tgt ⟨hx.1.le, hx.2.le⟩
                  have hβ0_diff : DifferentiableAt ℝ β0 x :=
                    (hβ0_c1 x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt one_ne_zero
                      |>.differentiableAt (Icc_mem_nhds hx.1 hx.2)
                  have hβ_deriv : deriv β x = deriv β0 x := by
                    have h1 := hβ0_diff.hasDerivAt.add_const ((m : ℝ) * L)
                    exact h1.deriv
                  have hβ0_src : β0 x ∈ Ioo U.a U.b := by
                    rw [← U.source_eq]; exact U.toOPH.map_target hx_tgt
                  have hev : α =ᶠ[𝓝 x] U.toOPH ∘ β0 := by
                    filter_upwards [hα_c1.continuous.continuousAt.preimage_mem_nhds
                      (U.toOPH.open_target.mem_nhds hx_tgt)] with y hy
                    exact (U.toOPH.right_inv hy).symm
                  have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) α x 1‖ =
                      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (U.toOPH ∘ β0) x 1‖ :=
                    congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖)
                      (vel_congr_of_eventuallyEq hev)
                  rw [mfderiv_comp_real_apply_one (U.mdifferentiableAt_toFun hβ0_src) hβ0_diff,
                      norm_smul, Real.norm_eq_abs, U.unit_speed _ hβ0_src, mul_one] at hnorm_eq
                  rw [← ofReal_norm, ← ofReal_norm, hnorm_eq, hβ_deriv,
                      Real.norm_eq_abs]
              _ = Manifold.pathELength 𝓘(ℝ, Space 1) α p0 p1 :=
                  (Manifold.pathELength_eq_lintegral_mfderiv_Ioo).symm
          refine ⟨β p1, hβ_p1_γ, ?_⟩
          calc ‖β p1 - a‖ₑ
              = ‖(β p1 - sk) + (sk - a)‖ₑ := by ring_nf
            _ ≤ ‖β p1 - sk‖ₑ + ‖sk - a‖ₑ := enorm_add_le _ _
            _ ≤ Manifold.pathELength 𝓘(ℝ, Space 1) α p0 p1 +
                Manifold.pathELength 𝓘(ℝ, Space 1) α 0 p0 := add_le_add hstep_len hsk_len
            _ = Manifold.pathELength 𝓘(ℝ, Space 1) α 0 p1 := by
                rw [add_comm, Manifold.pathELength_add hp0_nonneg hp0_le_p1]
      obtain ⟨sN, hsN_γ, hsN_len⟩ := hlifts N le_rfl
      have hNN : ((N : ℝ) / (N : ℝ)) = 1 := div_self hN_pos.ne'
      rw [hNN, hα1] at hsN_γ
      rw [hNN] at hsN_len
      have hsN_eq : (sN : AddCircle L) = (b : AddCircle L) := (hγ_eq_iff sN b).mp hsN_γ
      have hdist_le : edist (a : AddCircle L) (b : AddCircle L) ≤ ‖sN - a‖ₑ := by
        rw [← hsN_eq, edist_dist, dist_eq_norm, ← QuotientAddGroup.mk_sub, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖((a - sN : ℝ) : AddCircle L)‖
            ≤ ‖(a - sN : ℝ)‖ := QuotientAddGroup.norm_mk_le_norm
          _ = ‖sN - a‖ := norm_sub_rev a sN
      exact (hdist_le.trans hsN_len).trans_lt hα_len
  exact ⟨L, hL_pos, ⟨(IsometryEquiv.mk barγ hisom).symm⟩⟩

end UnitChartDefs

end

end OMA.P_mo_437584_R1_H1

theorem OMA.solution : OMA.R_mo_437584_R1.H1 := by
  intro M _ _ _ _ _ _ _ _
  exact OMA.P_mo_437584_R1_H1.exists_isometryEquiv_addCircle

