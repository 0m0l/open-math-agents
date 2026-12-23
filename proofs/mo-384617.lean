import OMAStatements.S_mo_384617
import Mathlib

namespace OMA_Helpers
open MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff Pointwise RealInnerProductSpace
open OMA.S_mo_384617

abbrev D := Euc 1
abbrev F := Fib 1
abbrev V := Bundle.Trivial D F

noncomputable section
abbrev μ : Measure D := Measure.hausdorffMeasure (↑(1 : ℕ))
lemma haar : μ.IsAddHaarMeasure := by
  simpa [D, Euc, μ] using isAddHaarMeasure_hausdorffMeasure (E := D)

lemma sec (s : D → F) : IsSmoothSec 1 1 D V s ↔ ContDiff ℝ ∞ s := by
  simp only [IsSmoothSec, ContMDiff, Bundle.contMDiffAt_section, contMDiffAt_iff_contDiffAt]
  rw [contDiff_iff_contDiffAt]
  rfl

lemma vf (s : D → D) : IsSmoothVF 1 D s ↔ ContDiff ℝ ∞ s :=
  contMDiff_vectorSpace_iff_contDiff (V := s)

lemma time (s : ℝ → D → F) (hs : IsSmoothTimeSec 1 1 D V s) :
    ContDiffOn ℝ ∞ (Function.uncurry s) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro z hz
  have h := (Bundle.contMDiffWithinAt_totalSpace.mp (hs z hz)).2
  have hid : ContMDiff 𝓘(ℝ, ℝ × D) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (fun x : ℝ × D => (x.1,x.2)) :=
    (contMDiff_prod_iff _).2 ((contMDiff_prod_module_iff _).1 contMDiff_id)
  exact (h.comp z hid.contMDiffAt.contMDiffWithinAt (Set.mapsTo_id _)).contDiffWithinAt

lemma dt (s : ℝ → D → F) (t : ℝ) (p : D) : dtSec (V := V) 1 s t p = deriv (fun a => s a p) t := by
  simp [dtSec, V]

def lc (p v : D) (s : D → D) := fderiv ℝ s p v

lemma lc_ok : IsLeviCivita 1 D lc := by
  unfold IsLeviCivita
  refine ⟨fun _ _ _ _ => map_add _ _ _, fun _ _ _ _ => map_smul _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro p v Y Z hY hZ
    exact DFunLike.congr_fun (fderiv_fun_add (((vf Y).mp hY).differentiable (by simp) p)
      (((vf Z).mp hZ).differentiable (by simp) p)) (show D from v)
  · intro p v f Y hf hY
    simp only [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (fderiv_fun_smul (hf.contDiff.differentiable (by simp) p)
      (((vf Y).mp hY).differentiable (by simp) p)) (show D from v)).trans (add_comm _ _)
  · intro X Y hX hY
    exact (vf _).mpr ((((vf Y).mp hY).fderiv_right (m := ∞) (by simp)).clm_apply ((vf X).mp hX))
  · intro p v Y Z hY hZ
    simp only [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (((((vf Y).mp hY).differentiable (by simp) p).hasFDerivAt.inner ℝ
      (((vf Z).mp hZ).differentiable (by simp) p).hasFDerivAt).fderiv) (show D from v)).trans (add_comm _ _)
  · intro X Y hX hY f hf p
    simp only [mfderiv_eq_fderiv]
    exact VectorField.fderiv_apply_lieBracket (E := D) (V := X) (W := Y) hf.contDiff.contDiffAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
      (((vf Y).mp hY).differentiable (by simp) p) (((vf X).mp hX).differentiable (by simp) p)

def h (_ : D) : F →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ := (innerₛₗ ℂ).flip

lemma herm : IsSmoothHermitian 1 1 D V h := by
  refine ⟨fun p u v => inner_conj_symm (𝕜 := ℂ) (show F from u) (show F from v), ?_, ?_, ?_⟩
  · intro p u
    exact inner_self_nonneg (𝕜 := ℂ) (x := (show F from u))
  · intro p u hu
    exact (re_inner_self_nonpos (𝕜 := ℂ) (x := (show F from u))).mp hu.le
  · intro s t hs ht
    exact (((sec t).mp ht).inner ℂ ((sec s).mp hs)).contMDiff

def e : D := EuclideanSpace.single 0 1
def d (f : D → F) (p : D) : F := fderiv ℝ f p e
def L (f : D → F) := d (d f)

lemma ds {f : D → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (d f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dc {f : D → F} (hf : HasCompactSupport f) : HasCompactSupport (d f) :=
  hf.fderiv_apply ℝ e

lemma ibp (f g : D → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) :
    ∫ p, inner ℂ (f p) (d g p) ∂μ = - ∫ p, inner ℂ (d f p) (g p) ∂μ := by
  let := haar
  have aux (a b : D → F) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport a) :
      Integrable (fun p => inner ℂ (a p) (b p)) μ := by
    apply (ha.inner ℂ hb).continuous.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hs
    intro x hx
    apply subset_tsupport
    exact fun h0 => hx (by simp [show a x = 0 from h0])
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (f := f) (g := g)
    (B := (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := F)).toContinuousLinearMap) (v := e)
    (aux _ _ (ds hf) hg (dc hc)) (aux _ _ hf (ds hg) hc) (aux _ _ hf hg hc)
    (fun p _ => hf.differentiable (by simp) p) (fun p _ => hg.differentiable (by simp) p)

lemma frame (a : D → D) (p : D) (ha : ContDiff ℝ ∞ a) (hu : ⟪a p, a p⟫ = 1)
    (s : D → F) (hs : ContDiff ℝ ∞ s) :
    L s p = fderiv ℝ (fun q => fderiv ℝ s q (a q)) p (a p) -
      fderiv ℝ s p (fderiv ℝ a p (a p)) := by
  have he : ⟪e, e⟫ = 1 := by simp [e]
  have hv : a p = a p 0 • e := by
    ext i
    fin_cases i
    simp [e]
  have ht : a p 0 * a p 0 = 1 := by
    rw [hv, real_inner_smul_left, real_inner_smul_right, he, mul_one] at hu
    exact hu
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  unfold L d
  rw [fderiv_clm_apply hd (ha.differentiable (by simp) p),
    fderiv_clm_apply hd (differentiableAt_const e)]
  simp
  rw [hv]
  simp [smul_smul, ht]

lemma lap : IsGeneralizedLaplacian 1 1 D lc V h L L := by
  refine ⟨fun p v s => fderiv ℝ (show D → F from s) p v, fun _ => 0,
    fun _ _ _ _ => map_add _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a v s
    exact (map_smul (fderiv ℝ (show D → F from s) p) a (show D from v)).trans
      (Complex.coe_smul a _).symm
  · intro p v s t hs ht
    exact DFunLike.congr_fun (fderiv_fun_add (((sec s).mp hs).differentiable (by simp) p)
      (((sec t).mp ht).differentiable (by simp) p)) (show D from v)
  · intro p v f s hf hs
    simp only [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (fderiv_fun_smul (hf.contDiff.differentiable (by simp) p)
      (((sec s).mp hs).differentiable (by simp) p)) (show D from v)).trans (add_comm _ _)
  · intro X s hX hs
    exact (sec _).mpr ((((sec s).mp hs).fderiv_right (m := ∞) (by simp)).clm_apply ((vf X).mp hX))
  · intro s hs
    exact (sec _).mpr (contDiff_const (c := (0 : F)))
  · intro p U E _ hp hE hU s hs
    simp only [Fin.sum_univ_one, LinearMap.zero_apply, add_zero]
    exact frame (E 0) p ((vf _).mp (hE 0)) ((hU p hp 0 0).trans (if_pos rfl)) s ((sec _).mp hs)
  · intro s hs
    exact (sec _).mpr (ds (ds ((sec _).mp hs)))
  · intro s t hs ht cs ct
    have a := (sec _).mp hs
    have b := (sec _).mp ht
    exact (ibp t (d s) b (ds a) ct).trans
      ((congrArg Neg.neg (ibp (d t) s (ds b) a (dc ct))).trans (neg_neg _))

abbrev Z := ℝ × D
abbrev ν : Measure Z := volume.prod μ

variable {c : Z → ℂ}

def Wild (c : Z → ℂ) : Prop :=
  (∀ z, c z = 1 ∨ c z = -1) ∧
  ∀ s : Set Z, MeasurableSet s → (∀ x ∈ s, ∀ y ∈ s, c x = c y) → ν s = 0

lemma vanish (hc : Wild c) (g : Z → ℂ) (hg : AEMeasurable g ν)
    (he : ∀ z, g z ≠ 0 → g z = c z) : ∀ᵐ z ∂ν, g z = 0 := by
  have aux (a : ℂ) (ha : a ≠ 0) : ∀ᵐ z ∂ν, g z ≠ a := by
    obtain ⟨t, hsub, ht, hte⟩ :=
      (nullMeasurableSet_eq_fun hg (aemeasurable_const (b := a))).exists_measurable_subset_ae_eq
    have eq (z) (hz : z ∈ t) : c z = a := by
      have h : g z = a := hsub hz
      exact (he z (h.symm ▸ ha)).symm.trans h
    have hn := hc.2 t ht (fun x hx y hy => (eq x hx).trans (eq y hy).symm)
    exact ae_iff.mpr (by simp only [not_not]; exact (measure_congr hte.symm).trans hn)
  filter_upwards [aux 1 one_ne_zero, aux (-1) (by simp)] with z h1 h2
  by_contra hn
  rw [he z hn] at h1 h2
  exact (hc.1 z).elim h1 h2

lemma zero_int (hc : Wild c) (ψ : Z → ℂ) (hp : Continuous ψ) :
    ∫ z, c z * ψ z ∂ν = 0 := by
  by_cases hi : Integrable (fun z => c z * ψ z) ν
  · have hz := vanish hc _ (hi.aemeasurable.div hp.measurable.aemeasurable) (by
      intro z hn
      by_cases h : ψ z = 0
      · simp [h] at hn
      · exact mul_div_cancel_right₀ _ h)
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with z h
    by_cases h' : ψ z = 0
    · simp [h']
    · exact (div_eq_zero_iff.mp h).resolve_right h'
  · exact integral_undef hi

lemma signs : ∃ c : Z → ℂ, Wild c := by
  let := haar
  let : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  let w := Real.sqrt 2 - (f (Real.sqrt 2) : ℝ)
  have hw : w ≠ 0 := sub_ne_zero.mpr (irrational_sqrt_two.ne_rat _)
  have hw' : f w = 0 := by
    unfold w
    rw [map_sub, ← Rat.smul_one_eq_cast, map_smul, hf, smul_eq_mul, mul_one, sub_self]
  let c : Z → ℂ := fun z => if Even ⌊f z.1⌋ then 1 else -1
  refine ⟨c, fun z => by unfold c; split <;> simp, ?_⟩
  intro s hs hc
  by_contra hn
  have hn' := Measure.sub_mem_nhds_zero_of_addHaar_pos ν s hs (pos_of_ne_zero hn)
  let g : ℝ → Z := fun x => (1 + x * w, 0)
  have hg : Continuous g := by unfold g; fun_prop
  have h0 : g (-1 / w) = 0 := by simp [g, div_mul_cancel₀ _ hw]
  obtain ⟨_, hq, q, rfl⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast (-1 / w))
    (g ⁻¹' (s - s)) (hg.continuousAt.preimage_mem_nhds (by rwa [h0]))
  obtain ⟨x, hx, y, hy, he⟩ := Set.mem_sub.mp (show g q ∈ s - s from hq)
  have he' : f x.1 = f y.1 + 1 := by
    have hh : x.1 - y.1 = 1 + (q : ℝ) * w := congrArg Prod.fst he
    have hh' := congrArg f hh
    rw [map_sub, map_add, hf, ← Rat.smul_def, map_smul, hw', smul_zero, add_zero] at hh'
    exact (sub_eq_iff_eq_add'.mp hh')
  have := hc x hx y hy
  simp only [c, he', Int.floor_add_one, Int.even_add_one] at this
  split_ifs at this <;> norm_num at *

abbrev U : Set Z := Set.Ioi 0 ×ˢ Set.univ
lemma op : IsOpen U := isOpen_Ioi.prod isOpen_univ

lemma global_test (s : ℝ → D → F) (hs : IsSmoothTimeSec 1 1 D V s)
    (ht : tsupport (Function.uncurry s) ⊆ U) : ContDiff ℝ ∞ (Function.uncurry s) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact (time s hs).contDiffAt (op.mem_nhds hz)
  · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (mt (@ht z) hz)

lemma spatial (s : ℝ → D → F) (hs : ContDiff ℝ ∞ (Function.uncurry s)) :
    ContDiff ℝ ∞ (fun z : Z => d (s z.1) z.2) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry (fun z : Z => s z.1)) :=
    hs.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact hh.fderiv_apply contDiff_snd contDiff_const (by simp)

lemma temporal (s : ℝ → D → F) (hs : ContDiff ℝ ∞ (Function.uncurry s)) :
    ContDiff ℝ ∞ (fun z : Z => deriv (fun a => s a z.2) z.1) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry (fun (z : Z) (a : ℝ) => s a z.2)) :=
    hs.comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact hh.fderiv_apply contDiff_fst (contDiff_const (c := (1 : ℝ))) (by simp)

def u (c : Z → ℂ) (b : F) (t : ℝ) (p : D) : F := c (t,p) • b

lemma irregular (hc : Wild c) (b : F) (hb : ‖b‖ = 1) (s : ℝ → D → F)
    (hs : IsSmoothTimeSec 1 1 D V s)
    (he : ∀ᵐ z ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod μ), s z.1 z.2 = u c b z.1 z.2) :
    False := by
  let := haar
  let : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  have ha : ∀ᵐ z ∂ν.restrict U, s z.1 z.2 = u c b z.1 z.2 := by
    unfold ν U
    rwa [← Measure.prod_restrict, Measure.restrict_univ]
  have hm : AEMeasurable (U.indicator c) ν := by
    rw [aemeasurable_indicator_iff op.measurableSet]
    have hcont : ContinuousOn (fun z : Z => inner ℂ b (s z.1 z.2)) U :=
      continuousOn_const.inner ((time s hs).continuousOn)
    apply (hcont.aemeasurable op.measurableSet).congr
    filter_upwards [ha] with z hz
    simp [hz, u, inner_self_eq_norm_sq_to_K, hb]
  have hz := vanish hc _ hm (by
    intro z hn
    by_cases h : z ∈ U
    · exact Set.indicator_of_mem h _
    · exact False.elim (hn (Set.indicator_of_notMem h _)))
  have hp := op.measure_pos ν (show U.Nonempty from ⟨(1,0), by simp [U]⟩)
  apply hp.ne'
  apply measure_mono_null _ (ae_iff.mp hz)
  intro z h
  change U.indicator c z ≠ 0
  rw [Set.indicator_of_mem h]
  rcases hc.1 z with h'|h' <;> simp [h']

lemma local_sq (hc : Wild c) (b : F) (hb : ‖b‖ = 1) (a t : ℝ) (K : Set D) (hk : IsCompact K) :
    IntegrableOn (fun z : Z => (hnorm (V := V) h z.2 (u c b z.1 z.2)) ^ 2)
      (Set.Icc a t ×ˢ K) ν := by
  let := haar
  let : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  have eq (z : Z) : hnorm (V := V) h z.2 (u c b z.1 z.2) = 1 := by
    change Real.sqrt (RCLike.re (inner ℂ (c z • b) (c z • b))) = 1
    rw [inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), norm_smul, hb]
    rcases hc.1 z with h'|h' <;> simp [h']
  simp_rw [eq]
  exact continuousOn_const.integrableOn_compact (isCompact_Icc.prod hk)

lemma tests (hc : Wild c) (b : F) (s : ℝ → D → F) (hs : IsSmoothTimeSec 1 1 D V s)
    (ht : tsupport (Function.uncurry s) ⊆ U) :
    ∫ z : Z, h z.2 (u c b z.1 z.2) (- dtSec (V := V) 1 s z.1 z.2 - L (s z.1) z.2) ∂ν = 0 := by
  have ha := global_test s hs ht
  have hh : ContDiff ℝ ∞ (fun z : Z => L (s z.1) z.2) :=
    spatial (fun t => d (s t)) (spatial s ha)
  have hg := ((temporal s ha).neg.sub hh).continuous
  simp_rw [dt]
  change ∫ z : Z, inner ℂ (-deriv (fun a => s a z.2) z.1 - L (s z.1) z.2) (c z • b) ∂ν = 0
  simp_rw [inner_smul_right]
  exact zero_int hc _ (hg.inner continuous_const)

end
end OMA_Helpers

open OMA_Helpers OMA.S_mo_384617

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384617.main) := by
  intro main
  obtain ⟨c, hc⟩ := signs
  let b : F := EuclideanSpace.single 0 1
  have hb : ‖b‖ = 1 := by simp [b]
  obtain ⟨s, hs, he⟩ := main 1 D 1 V h lc L L (u c b) le_rfl le_rfl herm lc_ok lap
    (fun a t K _ _ hk => local_sq hc b hb a t K hk)
    (fun s hs _ ht => tests hc b s hs ht)
  exact irregular hc b hb s hs he
