import OMAStatements.S_mo_283672

open OMA.S_mo_283672 OMA.S_mo_283672.Silva
open Set Filter
open scoped Pointwise Topology ContDiff RealInnerProductSpace

namespace OMA.P_mo_283672

variable {n : ℕ} {O : Set (E n)}

abbrev Sections (K : Body O) (m : ℕ) := BoundedContinuousFunction (OnePoint (E n) × K.carrier) (Jet n m)

noncomputable def extended (K : Body O) (m : ℕ) (f : E n → ℂ) (p : OnePoint (E n) × K.carrier) :
    Jet n m := p.1.elim 0 fun x => liftJet m f x p.2

theorem lift_cont (K : Body O) (m : ℕ) {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : E n × K.carrier => liftJet m f p.1 p.2) := by
  refine continuous_pi fun i => ?_
  exact ((continuous_fst.inner (continuous_subtype_val.comp continuous_snd)).rexp).smul
    (((contDiff_infty.mp hf i.val).continuous_iteratedFDeriv').comp continuous_fst)

noncomputable def sectionOf (K : Body O) (m : ℕ) {f : E n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in coclosedCompact (E n),
      ∀ y : K.carrier, ‖liftJet m f x y‖ < ε) : Sections K m :=
  BoundedContinuousFunction.mkOfCompact ⟨extended K m f, by
    rw [continuous_iff_continuousAt]
    rintro ⟨p, y⟩
    induction p using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      rw [nhds_prod_eq]
      have he : {x : OnePoint (E n) | ∀ z : K.carrier,
          ‖extended K m f (x, z)‖ < ε} ∈ 𝓝 OnePoint.infty := by
        rw [OnePoint.nhds_infty_eq]
        exact ⟨hd ε hε, by
          change ∀ z : K.carrier, ‖(0 : Jet n m)‖ < ε
          simpa only [norm_zero] using fun _ : K.carrier => hε⟩
      filter_upwards [Filter.mem_prod_iff.mpr ⟨_, he, univ, univ_mem, subset_rfl⟩]
        with q hq
      change dist (extended K m f q) 0 < ε
      rw [dist_zero_right]
      exact hq.1 q.2
    | coe x =>
      have he := (OnePoint.isOpenEmbedding_coe (X := E n)).prodMap
        (Topology.IsOpenEmbedding.id (X := K.carrier))
      exact (he.continuousAt_iff (g := extended K m f) (x := (x, y))).mp
        ((lift_cont K m hf).continuousAt (x := (x, y)))⟩

theorem test_mem (f : Test n) : (⇑f) ∈ H O := by
  refine ⟨f.contDiff, fun K m => ?_⟩
  let s := sectionOf K m f.contDiff fun ε hε => by
    filter_upwards [f.hasCompactSupport.compl_mem_coclosedCompact_of_isClosed isClosed_closure]
      with x hx y
    have hz : liftJet m f x y = 0 := by
      funext i
      have hn : x ∉ Function.support (iteratedFDeriv ℝ i.val (⇑f)) :=
        fun h => hx (tsupport_iteratedFDeriv_subset i.val (subset_closure h))
      simp [liftJet, Function.notMem_support.mp hn]
    simpa [hz] using hε
  exact ⟨‖s‖, fun x y => s.norm_coe_le_norm (x, y)⟩

theorem decay (hO : IsOpen O) (K : Body O) (m : ℕ) (f : H O) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in coclosedCompact (E n),
      ∀ y : K.carrier, ‖liftJet m f x y‖ < ε := by
  obtain ⟨r, hr, hsub⟩ := K.compact.exists_cthickening_subset_open hO K.sub
  let K' : Body O := ⟨K.carrier + Metric.closedBall 0 r,
    K.compact.add (isCompact_closedBall _ _), K.convex.add (convex_closedBall _ _), by
      rintro z ⟨y, hy, v, hv, rfl⟩
      exact hsub (Metric.closedBall_subset_cthickening hy r (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv))⟩
  obtain ⟨B, hB⟩ := f.property.2 K' m
  have hlim : Tendsto (fun x : E n => Real.exp (-(r * ‖x‖)) * B)
      (coclosedCompact (E n)) (𝓝 0) := by
    rw [coclosedCompact_eq_cocompact]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hr).mpr tendsto_norm_cocompact_atTop)).mul_const B
  intro ε hε
  have he := (Metric.tendsto_nhds.mp hlim) ε hε
  have hn : ∀ᶠ x : E n in coclosedCompact (E n), 1 ≤ ‖x‖ := by
    rw [coclosedCompact_eq_cocompact]
    exact tendsto_norm_cocompact_atTop.eventually_ge_atTop 1
  filter_upwards [he, hn] with x hx hx' y
  have hx0 : ‖x‖ ≠ 0 := by linarith
  let v : E n := (r / ‖x‖) • x
  have hv : v ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr.le (norm_nonneg _)), div_mul_cancel₀ _ hx0]
  let z : K'.carrier := ⟨(y : E n) + v, ⟨y, y.property, v, hv, rfl⟩⟩
  have hi : ⟪x, v⟫ = r * ‖x‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hl : liftJet m f x y = Real.exp (-(r * ‖x‖)) • liftJet m f x z := by
    funext i
    simp only [liftJet, Pi.smul_apply, smul_smul, ← Real.exp_add]
    change _ = Real.exp (-(r * ‖x‖) + ⟪x, (y : E n) + v⟫) • _
    rw [inner_add_right, hi, ← add_assoc, neg_add_cancel_comm]
  rw [hl, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hB x z) (Real.exp_pos _).le).trans_lt
    ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hx))

noncomputable def lift (hO : IsOpen O) (K : Body O) (m : ℕ) : H O →ₗ[ℂ] Sections K m where
  toFun f := sectionOf K m f.property.1 (decay hO K m f)
  map_add' f g := by
    apply BoundedContinuousFunction.ext
    rintro ⟨p, y⟩
    induction p using OnePoint.rec with
    | infty => exact (add_zero (0 : Jet n m)).symm
    | coe x =>
      change liftJet m ((↑f : E n → ℂ) + (↑g : E n → ℂ)) x y = liftJet m f x y + liftJet m g x y
      funext i
      simp only [liftJet, Pi.add_apply]
      rw [iteratedFDeriv_add_apply
        ((contDiff_infty.mp f.property.1 i.val).contDiffAt)
        ((contDiff_infty.mp g.property.1 i.val).contDiffAt), smul_add]
  map_smul' c f := by
    apply BoundedContinuousFunction.ext
    rintro ⟨p, y⟩
    induction p using OnePoint.rec with
    | infty =>
      change (0 : Jet n m) = c • (0 : Jet n m)
      funext i
      change (0 : ContinuousMultilinearMap ℝ (fun _ : Fin i.val => E n) ℂ) = c • 0
      apply ContinuousMultilinearMap.ext
      intro a
      change (0 : ℂ) = c * 0
      exact (mul_zero c).symm
    | coe x =>
      change liftJet m (c • (↑f : E n → ℂ)) x y = c • liftJet m f x y
      funext i
      simp only [liftJet, Pi.smul_apply]
      rw [iteratedFDeriv_const_smul_apply
        ((contDiff_infty.mp f.property.1 i.val).contDiffAt), smul_comm (Real.exp _) c]

theorem lift_bound (hO : IsOpen O) (K : Body O) (m : ℕ) (f : H O) {B : ℝ}
    (hB : 0 ≤ B) : ‖lift hO K m f‖ ≤ B ↔ Bound K m f B := by
  rw [BoundedContinuousFunction.norm_le hB]
  constructor
  · exact fun h x y => h (x, y)
  · rintro h ⟨p, y⟩
    induction p using OnePoint.rec with
    | infty =>
      change ‖(0 : Jet n m)‖ ≤ B
      simpa only [norm_zero] using hB
    | coe x => exact h x y

theorem extendFunctional {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W] (A : V →ₗ[ℂ] W) (F : V →ₗ[ℂ] ℂ)
    (C : ℝ) (hF : ∀ f, ‖F f‖ ≤ C * ‖A f‖) :
    ∃ L : W →L[ℂ] ℂ, ∀ f, L (A f) = F f := by
  have hk : LinearMap.ker A ≤ LinearMap.ker F := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    simpa [hf] using hF f
  let G : A.range →ₗ[ℂ] ℂ :=
    ((LinearMap.ker A).liftQ F hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hg (f : V) : G (A.rangeRestrict f) = F f := by
    change (LinearMap.ker A).liftQ F hk (A.quotKerEquivRange.symm (A.rangeRestrict f)) = _
    change (LinearMap.ker A).liftQ F hk
      (A.quotKerEquivRange.symm (A.quotKerEquivRange (Submodule.Quotient.mk f))) = F f
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hb (w : A.range) : ‖G w‖ ≤ C * ‖w‖ := by
    obtain ⟨f, hf⟩ := w.property
    have hw : A.rangeRestrict f = w := Subtype.ext hf
    rw [← hw, hg]
    exact hF f
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq A.range (G.mkContinuous C hb)
  exact ⟨L, fun f => (hL (A.rangeRestrict f)).trans (hg f)⟩

end OMA.P_mo_283672

open OMA.P_mo_283672

theorem OMA.solution : type_of% @OMA.S_mo_283672.main := by
  intro n O hO _ T
  constructor
  · rintro ⟨F, hF, K, m, C, _, hB⟩
    let A : H O →ₗ[ℂ] Sections K m := lift hO K m
    obtain ⟨L, hL⟩ := extendFunctional (V := H O) (W := Sections K m) A F C fun f =>
      hB f ‖A f‖ (norm_nonneg (A f)) fun x y => (A f).norm_coe_le_norm (x, y)
    refine ⟨K, m, L, fun f => ?_⟩
    obtain ⟨hf, he⟩ := hF f
    exact ⟨A ⟨f, hf⟩, fun _ => rfl, fun _ _ => rfl, (hL _).trans he⟩
  · rintro ⟨K, m, L, hL⟩
    let A : H O →ₗ[ℂ] Sections K m := lift hO K m
    let L' : Sections K m →L[ℂ] ℂ := L
    obtain ⟨C, hC, hCL⟩ :=
      ContinuousLinearMap.bound (E := Sections K m) (F := ℂ) (σ₁₂ := RingHom.id ℂ) L'
    refine ⟨L'.toLinearMap.comp A, fun f => ?_, K, m, C, hC.le, ?_⟩
    · let hf : (⇑f) ∈ H O := test_mem f
      obtain ⟨s, hs₀, hs, he⟩ := hL f
      have hj : A ⟨f, hf⟩ = s := by
        apply BoundedContinuousFunction.ext
        rintro ⟨p, y⟩
        induction p using OnePoint.rec with
        | infty => exact (hs₀ y).symm
        | coe x => exact (hs x y).symm
      exact ⟨hf, by change L (A ⟨f, hf⟩) = T f; rw [hj, he]⟩
    · intro f B hB hb
      exact (hCL (A f)).trans
        (mul_le_mul_of_nonneg_left ((lift_bound hO K m f hB).mpr hb) hC.le)
