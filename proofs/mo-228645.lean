import OMAStatements.S_mo_228645

open OMA.S_mo_228645 MeasureTheory Set Topology
open scoped unitInterval InnerProductSpace ContDiff

noncomputable section
namespace CircleProof
variable {n : ℕ}

lemma path_integral (c a b : E n) (t : I) :
    (harmonic c a b).1 t - (harmonic c a b).1 0 =
      ∫ u in {u : I | (u : ℝ) ∈ Ioc 0 (t : ℝ)}, (harmonic c a b).2 u := by
  let v : C(I, E n) := ⟨fun u => velocity a b u, by unfold velocity angle; fun_prop⟩
  have he : (harmonic c a b).2 =ᵐ[volume] v :=
    v.coeFn_toLp (p := 2) (𝕜 := ℝ) volume
  rw [integral_congr_ae (ae_restrict_of_ae he)]
  let s := Ioc (0 : ℝ) (t : ℝ)
  have hs : s ⊆ Icc (0 : ℝ) 1 := fun _ h => ⟨h.1.le, h.2.trans t.2.2⟩
  change _ = ∫ u in (Subtype.val : I → ℝ) ⁻¹' s, v u
  rw [← integral_indicator (show MeasurableSet ((Subtype.val : I → ℝ) ⁻¹' s) from
    measurableSet_Ioc.preimage continuous_subtype_val.measurable)]
  change wave c a b t - wave c a b 0 =
    ∫ u : I, s.indicator (velocity a b) u
  rw [integral_subtype measurableSet_Icc, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hs, ← intervalIntegral.integral_of_le t.2.1]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have d : HasDerivAt angle (2 * Real.pi) x := by
      simpa only [mul_one] using! (hasDerivAt_id' x).const_mul (2 * Real.pi)
    unfold wave velocity
    convert! ((d.cos.smul_const a).const_add c).add (d.sin.smul_const b) using 1
    ring_nf
  · exact Continuous.intervalIntegrable (by unfold velocity angle; fun_prop) _ _

lemma sphere (x v y : E n) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hy : ‖y‖ = 1)
    (h : ⟪x,v⟫_ℝ = 0) (k : ⟪y,v⟫_ℝ = 0) (t : ℝ) :
    ‖wave (OMA.S_mo_228645.midpoint x y) (halfDiff x y) (‖halfDiff x y‖ • v) t‖ = 1 := by
  let c := OMA.S_mo_228645.midpoint x y
  let a := halfDiff x y
  have ca : ⟪c,a⟫_ℝ = 0 := by
    simp [c, a, OMA.S_mo_228645.midpoint, halfDiff, inner_smul_left, inner_smul_right,
      inner_add_left, inner_sub_right, hx, hy,
      real_inner_comm y x]
    ring
  have cv : ⟪c,v⟫_ℝ = 0 := by simp [c, OMA.S_mo_228645.midpoint, inner_smul_left, inner_add_left, h, k]
  have av : ⟪a,v⟫_ℝ = 0 := by simp [a, halfDiff, inner_smul_left, inner_sub_left, h, k]
  have sum : ‖c‖ ^ 2 + ‖a‖ ^ 2 = 1 := by
    rw [sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero c a ca,
      show c + a = x by unfold c a OMA.S_mo_228645.midpoint halfDiff; module, hx, one_mul]
  change ‖c + Real.cos (angle t) • a + Real.sin (angle t) • ‖a‖ • v‖ = 1
  suffices hh : ‖c + Real.cos (angle t) • a + Real.sin (angle t) • ‖a‖ • v‖ ^ 2 = 1 by
    nlinarith [norm_nonneg (c + Real.cos (angle t) • a + Real.sin (angle t) • ‖a‖ • v)]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial,
    ca, cv, av, show ⟪a,c⟫_ℝ = 0 by rw [real_inner_comm, ca],
    show ⟪v,c⟫_ℝ = 0 by rw [real_inner_comm, cv],
    show ⟪v,a⟫_ℝ = 0 by rw [real_inner_comm, av], real_inner_self_eq_norm_sq, hv]
  linear_combination sum + ‖a‖ ^ 2 * Real.sin_sq_add_cos_sq (angle t)

lemma smoothH : ContDiff ℝ ∞ (fun p : Triple n => harmonic p.1 p.2.1 p.2.2) := by
  let L : Triple n →ₗ[ℝ] Graph n :=
    { toFun := fun p => harmonic p.1 p.2.1 p.2.2
      map_add' := by
        intro p q
        apply Prod.ext
        · ext1 t
          simp [OMA.S_mo_228645.harmonic, wave, smul_add]
          abel
        · simp only [OMA.S_mo_228645.harmonic, Prod.fst_add, Prod.snd_add, ← map_add]
          congr 1
          ext1 t
          simp [velocity, smul_add]
          abel
      map_smul' := by
        intro r p
        apply Prod.ext
        · ext1 t
          simp [OMA.S_mo_228645.harmonic, wave]
          module
        · simp only [OMA.S_mo_228645.harmonic, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, ← map_smul]
          congr 1
          ext1 t
          simp [velocity]
          module }
  exact L.toContinuousLinearMap.contDiff

def half : I := ⟨1/2, by constructor <;> norm_num⟩
def quarter : I := ⟨1/4, by constructor <;> norm_num⟩

def sample (z : Graph n) : Triple n := (z.1 0, z.1 quarter, z.1 half)

lemma samples (c a b : E n) :
    sample (harmonic c a b) = (c + a, c + b, c - a) := by
  have hh : angle half = Real.pi := by unfold angle half; dsimp; ring
  have hq : angle quarter = Real.pi / 2 := by unfold angle quarter; dsimp; ring
  simp [sample, OMA.S_mo_228645.harmonic, wave, hh, hq, show angle 0 = 0 by simp [angle],
    Real.cos_pi_div_two, Real.sin_pi_div_two, sub_eq_add_neg]

def rad (p : Triple n) := halfDiff p.1 p.2.2
def cen (p : Triple n) := OMA.S_mo_228645.midpoint p.1 p.2.2

lemma sc (p : Triple n) :
    sample (circle p) = (p.1, cen p + ‖rad p‖ • p.2.1, p.2.2) := by
  unfold circle
  rw [samples]
  unfold cen rad OMA.S_mo_228645.midpoint halfDiff
  apply Prod.ext
  · dsimp; module
  · apply Prod.ext
    · rfl
    · dsimp; module

def good (n : ℕ) := {p : Triple n | rad p ≠ 0}

lemma smoothR : ContDiff ℝ ∞ (rad (n := n)) := by unfold rad halfDiff; fun_prop
lemma smoothC : ContDiff ℝ ∞ (cen (n := n)) := by unfold cen OMA.S_mo_228645.midpoint; fun_prop

lemma smoothS : ContDiff ℝ ∞ (sample (n := n)) := by
  have e (t : I) : ContDiff ℝ ∞ (fun z : Graph n => z.1 t) :=
    (ContinuousMap.evalCLM ℝ t : C(I, E n) →L[ℝ] E n).contDiff.comp
      (show ContDiff ℝ ∞ (fun z : Graph n => z.1) from contDiff_fst)
  exact (e 0).prodMk ((e quarter).prodMk (e half))

def decode (p : Triple n) : Triple n :=
  (p.1, ‖rad p‖⁻¹ • (p.2.1 - cen p), p.2.2)

lemma smoothD : ContDiffOn ℝ ∞ decode (good n) := by
  have r := smoothR.contDiffOn.norm ℝ (s := good n) (fun _ h => h)
  exact contDiffOn_fst.prodMk (((r.inv (fun _ h => norm_ne_zero_iff.mpr h)).smul
    ((contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)).sub smoothC.contDiffOn)).prodMk
    (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)))

lemma smoothCircle : ContDiffOn ℝ ∞ circle (good n) := by
  have r := smoothR.contDiffOn.norm ℝ (s := good n) (fun _ h => h)
  have v : ContDiffOn ℝ ∞ (fun p : Triple n => p.2.1) (good n) := by fun_prop
  exact smoothH.comp_contDiffOn (smoothC.contDiffOn.prodMk
    (smoothR.contDiffOn.prodMk (r.smul v)))

lemma left (p : Triple n) (hp : p ∈ good n) : decode (sample (circle p)) = p := by
  rw [sc]
  change (p.1, ‖rad p‖⁻¹ • (cen p + ‖rad p‖ • p.2.1 - cen p), p.2.2) = p
  rw [add_sub_cancel_left, inv_smul_smul₀ (norm_ne_zero_iff.mpr hp)]

lemma into (p : Triple n) (hp : p ∈ good n) : sample (circle p) ∈ good n := by
  rw [sc]
  exact hp

lemma contains : domain n ∩ circle ⁻¹' critical n ⊆ good n := by
  rintro p ⟨_, x, v, hx, _, _, he⟩
  have eq := congrArg sample he
  rw [sc, samples, zero_add, zero_add, zero_sub] at eq
  have h : rad p = x := by
    unfold rad halfDiff
    rw [show p.1 = x from congrArg Prod.fst eq,
      show p.2.2 = -x from congrArg (fun q => q.2.2) eq]
    module
  change rad p ≠ 0
  rw [h]
  exact norm_ne_zero_iff.mp (by rw [hx]; norm_num)

lemma onto : SurjOn circle (domain n ∩ circle ⁻¹' critical n) (critical n) := by
  rintro _ ⟨x, v, hx, hv, h, rfl⟩
  have eq : circle (x, v, -x) = harmonic 0 x v := by
    have d : halfDiff x (-x) = x := by unfold halfDiff; module
    simp [circle, OMA.S_mo_228645.midpoint, d, hx]
  refine ⟨(x, v, -x), ⟨⟨hx, hv, by simpa using hx, h, by simp [h]⟩, ?_⟩, eq⟩
  exact ⟨x, v, hx, hv, h, eq⟩

lemma embed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} {f : X → Y} {g : Y → X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g t) (hm : MapsTo f s t)
    (hl : LeftInvOn g f s) : IsEmbedding (fun p : s => f p.val) := by
  let F : s → t := fun p => ⟨f p, hm p.property⟩
  have hF : Continuous F := hf.restrict.subtype_mk _
  have hG : Continuous (fun q : t => g q.val) := hg.restrict
  have hi : IsInducing F := by
    apply IsInducing.of_comp hF hG
    rw [show (fun q : t => g q.val) ∘ F = (Subtype.val : s → X) from
      funext fun p => hl p.property]
    exact IsEmbedding.subtypeVal.isInducing
  have he : IsEmbedding F := ⟨hi, fun p q h =>
    Subtype.ext (hl.injOn p.property q.property (congrArg Subtype.val h))⟩
  exact IsEmbedding.subtypeVal.comp he

lemma loops : MapsTo circle (domain n) (freeLoops n) := by
  rintro ⟨x, v, y⟩ ⟨hx, hv, hy, h, k⟩
  refine ⟨?_, fun t => sphere x v y hx hv hy h k t, path_integral _ _ _⟩
  simp [circle, OMA.S_mo_228645.harmonic, wave, angle, Real.cos_two_pi, Real.sin_two_pi]

end CircleProof

open CircleProof

theorem OMA.solution : type_of% @OMA.S_mo_228645.main := by
  intro n _
  have ho : IsOpen (good n) := isOpen_ne_fun smoothR.continuous continuous_const
  have hm : MapsTo circle (domain n ∩ good n) (sample ⁻¹' good n) :=
    fun p hp => into p hp.2
  have hl : LeftInvOn (decode ∘ sample) circle (domain n ∩ good n) :=
    fun p hp => left p hp.2
  have hd : ContDiffOn ℝ ∞ (decode ∘ sample) (sample ⁻¹' good n) :=
    smoothD.comp smoothS.contDiffOn (fun _ h => h)
  refine ⟨loops, good n, sample ⁻¹' good n, decode ∘ sample, ho,
    ho.preimage smoothS.continuous, contains, hm, smoothCircle, hd, hl,
    embed (smoothCircle.continuousOn.mono inter_subset_right) hd.continuousOn hm hl,
    fun _ h => h.2, ?_, onto⟩
  intro p hp q hq he
  exact hl.injOn ⟨hp.1, contains hp⟩ ⟨hq.1, contains hq⟩ he

end
