import OMAStatements.S_mo_328117
import Mathlib
namespace OMA_Helpers
open Set Filter Topology Manifold ContDiff Real Bundle
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 5)
def mk5 (a b c d e : ℝ) : E := !₂[a,b,c,d,e]
@[simp] lemma m0 (a b c d e : ℝ) : mk5 a b c d e 0 = a := rfl
@[simp] lemma m1 (a b c d e : ℝ) : mk5 a b c d e 1 = b := rfl
@[simp] lemma m2 (a b c d e : ℝ) : mk5 a b c d e 2 = c := rfl
@[simp] lemma m3 (a b c d e : ℝ) : mk5 a b c d e 3 = d := rfl
@[simp] lemma m4 (a b c d e : ℝ) : mk5 a b c d e 4 = e := rfl
lemma ext5 {v w : E} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3) (h4 : v 4 = w 4) : v = w := by
  ext i; fin_cases i <;> assumption
lemma cd5 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b c d e : F → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (fun x => mk5 (a x) (b x) (c x) (d x) (e x)) := by
  rw [contDiff_euclidean]; intro i; fin_cases i <;> assumption
lemma co (i : Fin 5) : ContDiff ℝ ∞ (fun v : E => v i) := contDiff_euclidean.1 contDiff_id i
def gm (a b c d e : ℝ) (v : E) : E :=
  mk5 (v 0+a) (v 1+b) (v 2+c+a*v 1) (v 3+d) (v 4+e)
def L (a : ℝ) : E →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := fun v => mk5 (v 0) (v 1) (v 2+a*v 1) (v 3) (v 4)
    map_add' := by intro v w; apply ext5 <;> simp; ring
    map_smul' := by intro v w; apply ext5 <;> simp; ring }
lemma La (a : ℝ) (v : E) : L a v = mk5 (v 0) (v 1) (v 2+a*v 1) (v 3) (v 4) := rfl
lemma detL (a : ℝ) : 0 < LinearMap.det (L a).toLinearMap := by
  have h1 : (L a).toLinearMap = (L (a/2)).toLinearMap ∘ₗ (L (a/2)).toLinearMap := by
    ext1 v; show L a v = L (a/2) (L (a/2) v)
    simp only [La]; apply ext5 <;> simp; ring
  have h2 : (LinearMap.id : E →ₗ[ℝ] E) = (L (a/2)).toLinearMap ∘ₗ (L (-(a/2))).toLinearMap := by
    ext1 v; show v = L (a/2) (L (-(a/2)) v)
    simp only [La]; apply ext5 <;> simp
  have h3 := congrArg LinearMap.det h2
  rw [LinearMap.det_comp, LinearMap.det_id] at h3
  rw [h1, LinearMap.det_comp]
  exact mul_self_pos.2 (left_ne_zero_of_mul_eq_one h3.symm)
lemma geq (a b c d e : ℝ) : gm a b c d e = fun v => L a v + mk5 a b c d e := by
  funext v; simp only [La, gm]; apply ext5 <;> simp; ring
lemma gd (a b c d e : ℝ) (v : E) : HasFDerivAt (gm a b c d e) (L a) v := by
  rw [geq]; exact (L a).hasFDerivAt.add_const _
lemma gc (a b c d e : ℝ) : ContDiff ℝ ∞ (gm a b c d e) := by
  rw [geq]; exact (L a).contDiff.add contDiff_const
def Rel (v w : E) : Prop := ∃ a b c d e : ℤ, w = gm a b c (2*π*d) (2*π*e) v
lemma ri (v w : E) : Rel v w ↔ (∃ a : ℤ, w 0 - v 0 = a) ∧ (∃ a : ℤ, w 1 - v 1 = a) ∧
    (∃ a : ℤ, w 2 - v 2 - (w 0 - v 0)*v 1 = a) ∧ (∃ a : ℤ, (w 3 - v 3)/(2*π) = a) ∧
    (∃ a : ℤ, (w 4 - v 4)/(2*π) = a) := by
  constructor
  · rintro ⟨a,b,c,d,e,rfl⟩
    refine ⟨⟨a,?_⟩,⟨b,?_⟩,⟨c,?_⟩,⟨d,?_⟩,⟨e,?_⟩⟩ <;> simp [gm]
    ring
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩
    refine ⟨a,b,c,d,e,?_⟩
    rw [div_eq_iff (by positivity)] at hd he
    rw [ha] at hc
    apply ext5 <;> simp [gm] <;> linarith
instance S : Setoid E where
  r := Rel
  iseqv := by
    refine ⟨fun v => ⟨0,0,0,0,0,?_⟩,?_,?_⟩
    · apply ext5 <;> simp [gm]
    · rintro v w ⟨a,b,c,d,e,rfl⟩
      refine ⟨-a,-b,-c+a*b,-d,-e,?_⟩
      apply ext5 <;> simp [gm]; ring
    · rintro u v w ⟨a,b,c,d,e,rfl⟩ ⟨f,g,h,i,j,rfl⟩
      refine ⟨a+f,b+g,c+h+f*b,d+i,e+j,?_⟩
      apply ext5 <;> simp [gm] <;> ring
def M : Type := Quotient S
instance : TopologicalSpace M := inferInstanceAs (TopologicalSpace (Quotient S))
def q : E → M := Quotient.mk S
lemma qe {v w : E} : q v = q w ↔ Rel v w := Quotient.eq (r := S)
lemma qs : Function.Surjective q := Quotient.mk_surjective
lemma qc : Continuous q := continuous_quotient_mk'
lemma qg (a b c d e : ℤ) (v : E) : q (gm a b c (2*π*d) (2*π*e) v) = q v :=
  (qe.2 ⟨a,b,c,d,e,rfl⟩).symm
lemma qo : IsOpenMap q := by
  intro U hU
  have h : q ⁻¹' (q '' U) = ⋃ (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (e : ℤ),
      gm a b c (2*π*d) (2*π*e) ⁻¹' U := by
    ext v; simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨a,b,c,d,e,rfl⟩ := qe.1 h.symm
      exact ⟨a,b,c,d,e,hw⟩
    · rintro ⟨a,b,c,d,e,h⟩
      exact ⟨_,h,qg _ _ _ _ _ _⟩
  change IsOpen (q ⁻¹' (q '' U))
  rw [h]
  exact isOpen_iUnion fun a => isOpen_iUnion fun b => isOpen_iUnion fun c => isOpen_iUnion fun d =>
    isOpen_iUnion fun e => hU.preimage (gc _ _ _ _ _).continuous
lemma oq : IsOpenQuotientMap q := ⟨qs,qc,qo⟩
instance : T2Space M := by
  rw [t2Space_iff_of_isOpenQuotientMap oq]
  have hc : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have key : ∀ f : E × E → ℝ, Continuous f → IsClosed {p | ∃ a : ℤ, f p = a} := by
    intro f hf
    convert hc.preimage hf using 1
    ext p; simp [eq_comm]
  have c1 : ∀ i, Continuous (fun p : E × E => p.1 i) := fun i => (co i).continuous.comp continuous_fst
  have c2 : ∀ i, Continuous (fun p : E × E => p.2 i) := fun i => (co i).continuous.comp continuous_snd
  simp only [qe,ri]
  refine (key _ ((c2 0).sub (c1 0))).inter ((key _ ((c2 1).sub (c1 1))).inter ((key _ ?_).inter
    ((key _ (((c2 3).sub (c1 3)).div_const _)).inter (key _ (((c2 4).sub (c1 4)).div_const _)))))
  exact ((c2 2).sub (c1 2)).sub (((c2 0).sub (c1 0)).mul (c1 1))
instance : SecondCountableTopology M := oq.isQuotientMap.secondCountableTopology qo
instance : ConnectedSpace M := qs.connectedSpace qc
instance : CompactSpace M := by
  have hK : IsCompact ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ => mk5 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ''
     (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 (2*π) ×ˢ Icc 0 (2*π))) := by
    apply IsCompact.image
    · exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
        (isCompact_Icc.prod isCompact_Icc)))
    · exact (cd5 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).continuous
  constructor
  convert hK.image qc
  symm; rw [eq_univ_iff_forall]
  intro m; obtain ⟨v,rfl⟩ := qs m
  have hp : (0:ℝ) < 2 * π := by positivity
  have fr : ∀ x : ℝ, x + ((-⌊x⌋ : ℤ) : ℝ) ∈ Icc (0:ℝ) 1 := fun x => by
    push_cast
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  have fr2 : ∀ x : ℝ, x + 2 * π * ((-⌊x/(2*π)⌋ : ℤ) : ℝ) ∈ Icc (0:ℝ) (2*π) := fun x => by
    have := fr (x/(2*π))
    have e : x + 2 * π * ((-⌊x/(2*π)⌋ : ℤ) : ℝ) = 2 * π * (x/(2*π) + ((-⌊x/(2*π)⌋ : ℤ) : ℝ)) := by
      field_simp
    rw [e]; constructor
    · exact mul_nonneg hp.le this.1
    · nlinarith [this.2]
  refine ⟨_,⟨(_,_,_,_,_),⟨fr (v 0), fr (v 1), fr (v 2 + (-⌊v 0⌋ : ℤ) * v 1), fr2 (v 3), fr2 (v 4)⟩,rfl⟩,?_⟩
  rw [← qg (-⌊v 0⌋) (-⌊v 1⌋) (-⌊v 2 + (-⌊v 0⌋ : ℤ) * v 1⌋) (-⌊v 3/(2*π)⌋) (-⌊v 4/(2*π)⌋) v]
  congr 1
  apply ext5 <;> simp [gm]; ring
lemma qi (x : E) : InjOn q (Metric.ball x (1/4)) := by
  intro v hv w hw h
  have hd : ∀ i, |w i - v i| < 1/2 := by
    intro i
    have h1 : dist w v < 1/2 := by
      have := dist_triangle_right w v x
      rw [Metric.mem_ball] at hv hw; linarith
    have h2 := PiLp.norm_apply_le (w - v) i
    rw [dist_eq_norm] at h1
    simpa using h2.trans_lt h1
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd'⟩,⟨e,he⟩⟩ := (ri _ _).1 (qe.1 h)
  have z : ∀ a : ℤ, |(a:ℝ)| < 1 → a = 0 := fun a h => by
    rw [← Int.abs_lt_one_iff]; exact_mod_cast h
  have a0 : a = 0 := z a (by rw [← ha]; linarith [hd 0])
  have b0 : b = 0 := z b (by rw [← hb]; linarith [hd 1])
  subst a0 b0
  rw [ha] at hc
  have c0 : c = 0 := z c (by rw [← hc]; simpa using (hd 2).trans (by norm_num))
  have pi1 : (1:ℝ) < 2 * π := by linarith [pi_gt_three]
  have dd : ∀ i, |(w i - v i)/(2*π)| < 1 := fun i => by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*π), div_lt_one (by positivity)]
    linarith [hd i]
  have d0 : d = 0 := z d (by rw [← hd']; exact dd 3)
  have e0 : e = 0 := z e (by rw [← he]; exact dd 4)
  subst c0 d0 e0
  rw [div_eq_iff (by positivity)] at hd' he
  simp at ha hb hc hd' he
  apply ext5 <;> linarith
def loc (x : E) : OpenPartialHomeomorph E M :=
  OpenPartialHomeomorph.ofContinuousOpen ((qi x).toPartialEquiv q _) qc.continuousOn qo
    Metric.isOpen_ball
lemma lc (x : E) : ⇑(loc x) = q := rfl
def rep (m : M) : E := (qs m).choose
lemma qr (m : M) : q (rep m) = m := (qs m).choose_spec
lemma center (x : E) : x ∈ (loc x).source := Metric.mem_ball_self (by norm_num : (0:ℝ) < 1/4)
instance : ChartedSpace E M where
  atlas := range fun x => (loc x).symm
  chartAt m := (loc (rep m)).symm
  mem_chart_source m := by
    have h := (loc (rep m)).map_source (center _)
    rwa [lc,qr] at h
  chart_mem_atlas m := ⟨_,rfl⟩
lemma tr (x y z : E) (hy : y ∈ (loc z).source) (h : q x = q y) :
    ∃ a b c d e : ℤ, y = gm a b c (2*π*d) (2*π*e) x ∧
      (fun v => (loc z).symm (q v)) =ᶠ[𝓝 x] gm a b c (2*π*d) (2*π*e) := by
  obtain ⟨a,b,c,d,e,rfl⟩ := qe.1 h
  refine ⟨a,b,c,d,e,rfl,?_⟩
  filter_upwards [(gc a b c (2*π*d) (2*π*e)).continuous.continuousAt.preimage_mem_nhds
    ((loc z).open_source.mem_nhds hy)] with v hv
  rw [← qg a b c d e v, ← lc z]
  exact (loc z).left_inv hv
lemma tr' (x z : E) (hx : q x ∈ (loc z).target) :
    ∃ a b c d e : ℤ,
      (fun v => (loc z).symm (q v)) =ᶠ[𝓝 x] gm a b c (2*π*d) (2*π*e) := by
  obtain ⟨a,b,c,d,e,-,h⟩ := tr x ((loc z).symm (q x)) z ((loc z).map_target hx)
    (by rw [← lc z]; exact ((loc z).right_inv hx).symm)
  exact ⟨a,b,c,d,e,h⟩
instance : IsManifold (𝓡 5) ∞ M := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  intro v hv
  simp at hv
  obtain ⟨a,b,c,d,e,h⟩ := tr' v y (by simpa [lc] using hv.2)
  exact ((gc a b c (2*π*d) (2*π*e)).contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt
lemma oriented : OMA.S_mo_328117.OrientedAtlas 5 M := by
  refine ⟨range fun x => (loc x).symm,?_,?_,?_⟩
  · intro e he; exact StructureGroupoid.subset_maximalAtlas _ he
  · rw [eq_univ_iff_forall]; intro m
    exact mem_iUnion₂.2 ⟨chartAt E m,⟨_,rfl⟩,mem_chart_source E m⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ p ⟨hp1,hp2⟩
    have hp : q ((loc x).symm p) = p := (loc x).right_inv hp1
    obtain ⟨a,b,c,d,e,h⟩ := tr' ((loc x).symm p) y (by rw [hp]; exact hp2)
    change 0 < LinearMap.det (fderiv ℝ (fun v => (loc y).symm (q v)) ((loc x).symm p)).toLinearMap
    rw [h.fderiv_eq, (gd _ _ _ _ _ _).fderiv]; exact detL _
def V (v : E) : E :=
  mk5 (2*sin (v 4)*cos (v 4)*cos (v 3)) (2*sin (v 4)*cos (v 4)*sin (v 3))
    (v 0*(2*sin (v 4)*cos (v 4)*sin (v 3))-cos (v 4)^2) (2*sin (v 4)^2) 0
def X (m : M) : TangentSpace (𝓡 5) m := V (rep m)
lemma smq : ContMDiff (𝓡 5) (𝓡 5) ∞ q := by
  intro x
  obtain ⟨a,b,c,d,e,_,h⟩ := tr x _ _ (center _) (qr (q x)).symm
  exact contMDiffAt_iff.mpr ⟨qc.continuousAt,
    ((gc a b c (2*π*d) (2*π*e)).contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt⟩
lemma dq (x : E) : mfderiv (𝓡 5) (𝓡 5) q x (V x) = X (q x) := by
  obtain ⟨a,b,c,d,e,hr,h⟩ := tr x _ _ (center _) (qr (q x)).symm
  rw [(smq.mdifferentiable (by simp) x).mfderiv]
  change fderivWithin ℝ (fun v => (loc (rep (q x))).symm (q v)) (range (id : E → E)) x (V x) = V (rep (q x))
  rw [range_id, fderivWithin_univ, h.fderiv_eq, (gd _ _ _ _ _ _).fderiv, hr, La]
  apply ext5 <;> simp [V,gm,show 2*π*d = d*(2*π) by ring, show 2*π*e = e*(2*π) by ring]; ring
lemma smX : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (fun m => (⟨m,X m⟩ : TangentBundle (𝓡 5) M)) := by
  have hv : ContDiff ℝ ∞ V := by
    unfold V
    apply cd5 <;> fun_prop (disch := exact co _)
  have ht : ContMDiff (𝓡 5) (𝓡 5).tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle (𝓡 5) E)) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 5)).comp (M' := ModelProd E E) (f := fun x : E => ((x,V x) : ModelProd E E)) (contMDiff_id.prodMk_space hv.contMDiff)
  have hh := (smq.contMDiff_tangentMap (m := ∞) (by simp)).comp ht
  intro m
  apply ((hh _).comp m (contMDiffAt_extChartAt (I := 𝓡 5) (n := ∞) (x := m))).congr_of_eventuallyEq
  filter_upwards [(chartAt E m).open_source.mem_nhds (mem_chart_source E m)] with y hy
  change _ = (⟨q (chartAt E m y),mfderiv (𝓡 5) (𝓡 5) q _ (V (chartAt E m y))⟩ : TangentBundle (𝓡 5) M)
  rw [dq, show q (chartAt E m y) = y from (chartAt E m).left_inv hy]
def path (A B C u θ : ℝ) : E :=
  let r := cos u / sin u
  mk5 (A+r*sin θ) (B-r*cos θ) (C-A*r*cos θ-r^2/2*(sin θ*cos θ)) θ u
def cv (A B C u θ t : ℝ) := path A B C u (θ+2*sin u^2*t)
def vert (v : E) (t : ℝ) := mk5 (v 0) (v 1) (v 2-t) (v 3) (v 4)
def Good (f : ℝ → E) := ContDiff ℝ ∞ f ∧ ∀ t, deriv f t = V (f t)
lemma good (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (h : ∀ t i, HasDerivAt (fun s => f s i) (V (f t) i) t) : Good f := by
  refine ⟨hf,fun t => ?_⟩
  ext i
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    ((hf.differentiable (by simp) t).hasDerivAt)).unique (h t i)
lemma gv (v : E) (h : sin (v 4) = 0) : Good (vert v) := by
  have hc : cos (v 4)^2 = 1 := by simpa [h] using sin_sq_add_cos_sq (v 4)
  apply good
  · unfold vert; apply cd5 <;> fun_prop
  intro t i
  fin_cases i <;> norm_num [vert,V,h,hc] <;> try exact hasDerivAt_const _ _
  simpa using (hasDerivAt_id' t).const_sub (v 2)
lemma gp (A B C u θ : ℝ) (hu : sin u ≠ 0) : Good (cv A B C u θ) := by
  apply good
  · unfold cv path; dsimp; apply cd5 <;> fun_prop
  intro t i
  let r := cos u / sin u
  have ht := ((hasDerivAt_id' t).const_mul (2*sin u^2)).const_add θ
  have hs := ht.sin
  have hc := ht.cos
  fin_cases i
  · convert! (hs.const_mul r).const_add A using 1; simp [V,cv,path,r]; field_simp
  · convert! (hc.const_mul r).const_sub B using 1; simp [V,cv,path,r]; field_simp
  · convert! ((hc.const_mul (A*r)).const_sub C).sub ((hs.mul hc).const_mul (r^2/2)) using 1; simp [V,cv,path,r]
    field_simp
    linear_combination cos u ^ 2 * sin_sq_add_cos_sq (θ+sin u^2*2*t)
  · simpa [V,cv,path] using ht
  · exact hasDerivAt_const _ _
lemma integral {f : ℝ → E} (h : Good f) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 5) ∞ (q ∘ f) ∧
    ∀ t, mfderiv 𝓘(ℝ,ℝ) (𝓡 5) (q ∘ f) t (1 : ℝ) = X (q (f t)) := by
  refine ⟨smq.comp h.1.contMDiff,fun t => ?_⟩
  rw [mfderiv_comp t (smq.mdifferentiable (by simp) _) (h.1.contMDiff.mdifferentiable (by simp) _)]
  change mfderiv (𝓡 5) (𝓡 5) q _ (mfderiv 𝓘(ℝ,ℝ) (𝓡 5) f t (1 : ℝ)) = _
  rw [mfderiv_eq_fderiv]
  change mfderiv (𝓡 5) (𝓡 5) q _ (deriv f t) = _
  exact (congrArg (fun w : E => mfderiv (𝓡 5) (𝓡 5) q (f t) w) (h.2 t)).trans (dq _)
lemma ic {f : ℝ → M} (h : ContMDiff 𝓘(ℝ,ℝ) (𝓡 5) ∞ f)
    (d : ∀ t, mfderiv 𝓘(ℝ,ℝ) (𝓡 5) f t (1 : ℝ) = X (f t)) : IsMIntegralCurve f X := by
  intro t
  have he : mfderiv 𝓘(ℝ,ℝ) (𝓡 5) f t = (1 : ℝ →L[ℝ] ℝ).smulRight (X (f t)) := by
    apply ContinuousLinearMap.ext_ring
    exact (d t).trans (one_smul ℝ (X (f t))).symm
  exact he ▸ (h.mdifferentiable (by simp) t).hasMFDerivAt
lemma unq {f : ℝ → E} (hf : Good f) {y : M}
    (hy : OMA.S_mo_328117.SameLeaf 5 M X (q (f 0)) y) : ∃ t, q (f t) = y := by
  obtain ⟨g,hg,h0,hd,t,rfl⟩ := hy
  have he : g = q ∘ f := isMIntegralCurve_eq_of_contMDiff
    (fun s => by simp [ModelWithCorners.IsInteriorPoint]) (smX.of_le (by simp))
    (ic hg hd) (ic (integral hf).1 (integral hf).2) h0
  exact ⟨t,congrFun he.symm t⟩
lemma gap {s t T : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T)
    (a : ℤ) (h : t-s = a*T) : s = t := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    nlinarith [hs.1,hs.2,ht.1]
  · subst a; simp at h; linarith
  · have : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    nlinarith [ht.1,ht.2,hs.1]
lemma start (v : E) : ∃ A B C, cv A B C (v 4) (v 3) 0 = v := by
  let r := cos (v 4)/sin (v 4)
  let A := v 0-r*sin (v 3)
  refine ⟨A,v 1+r*cos (v 3),v 2+A*r*cos (v 3)+r^2/2*(sin (v 3)*cos (v 3)),?_⟩
  apply ext5 <;> simp [cv,path,A,r]; ring
lemma fol : OMA.S_mo_328117.IsCircleFoliation 5 M X := by
  refine ⟨smX,?_,?_⟩
  · intro m h
    change V (rep m) = (0:E) at h
    have h3 := congrArg (fun v : E => v 3) h
    have h2 := congrArg (fun v : E => v 2) h
    simp [V] at h3
    simp [V,h3] at h2
    simpa [h3,h2] using sin_sq_add_cos_sq (rep m 4)
  intro x
  obtain ⟨v,rfl⟩ := qs x
  by_cases hu : sin (v 4) = 0
  · obtain ⟨hc,hd⟩ := integral (gv v hu)
    refine ⟨_,1,one_pos,hc,?_,hd,?_,?_⟩
    · change q (vert v 0) = q v
      congr 1; apply ext5 <;> simp [vert]
    · intro t
      apply qe.mpr
      refine ⟨0,0,1,0,0,?_⟩
      apply ext5 <;> simp [gm,vert]; ring
    · intro s hs t ht he
      obtain ⟨a,ha⟩ := ((ri _ _).mp (qe.mp he)).2.2.1
      simp [vert] at ha
      apply gap hs ht (-a); push_cast; linarith
  obtain ⟨A,B,C,h0⟩ := start v
  obtain ⟨hc,hd⟩ := integral (gp A B C _ (v 3) hu)
  refine ⟨_,2*π/(2*sin (v 4)^2),by positivity,hc,congrArg q h0,hd,?_,?_⟩
  · intro t
    apply qe.mpr
    refine ⟨0,0,0,-1,0,?_⟩
    have he : v 3+2*sin (v 4)^2*(t+2*π/(2*sin (v 4)^2)) = v 3+2*sin (v 4)^2*t+2*π := by
      field_simp; ring
    apply ext5 <;> simp [gm,cv,path,he]
  · intro s hs t ht he
    obtain ⟨a,ha⟩ := ((ri _ _).mp (qe.mp he)).2.2.2.1
    simp only [cv,path,m3] at ha
    apply gap hs ht a
    rw [div_eq_iff (by positivity)] at ha
    field_simp
    linarith
def base (u : ℝ) := mk5 0 0 0 0 u
def U := q '' {v | |v 0| < 1/4}
lemma far (u : ℝ) (hu : 0 < sin u) (hh : sin u < cos u) :
    ∃ y ∉ U, OMA.S_mo_328117.SameLeaf 5 M X (q (base u)) y := by
  obtain ⟨A,B,C,h0⟩ := start (base u)
  change cv A B C u 0 0 = base u at h0
  have ha := congrArg (fun v : E => v 0) h0
  simp [cv,path,base] at ha
  subst A
  let f := cv 0 B C u 0
  obtain ⟨hc,hd⟩ := integral (gp 0 B C u 0 hu.ne')
  have hf : Continuous (fun t => f t 0) := (co 0).continuous.comp (gp 0 B C u 0 hu.ne').1.continuous
  let T := π/2/(2*sin u^2)
  have he : f T 0 = cos u / sin u := by
    have e : 2*sin u^2*T = π/2 := by unfold T; field_simp
    simp [f,cv,path,e]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show 0 ≤ T by unfold T; positivity)
    hf.continuousOn (show (1:ℝ)/2 ∈ Icc (f 0 0) (f T 0) by
      rw [he]; constructor
      · norm_num [f,cv,path]
      · rw [le_div_iff₀ hu]; linarith)
  refine ⟨q (f t),?_,_,hc,congrArg q h0,hd,t,rfl⟩
  rintro ⟨w,hw,hw'⟩
  obtain ⟨a,ha⟩ := ((ri _ _).mp (qe.mp hw')).1
  change |w 0| < 1/4 at hw
  change f t 0 = 1/2 at ht
  have : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith [(abs_lt.mp hw).2])
  have : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  linarith [(abs_lt.mp hw).1]
lemma noact : ¬ OMA.S_mo_328117.InducedByCircleAction 5 M X := by
  rintro ⟨act,hc,h0,hm,h1,ho⟩
  let F : ℝ × M → M := fun p => act p.1 p.2
  let K := Prod.snd '' ((Icc (0:ℝ) 1 ×ˢ (univ : Set M)) ∩ F ⁻¹' Uᶜ)
  have hu : IsOpen U := qo _ (isOpen_lt (co 0).continuous.abs continuous_const)
  have hk : IsClosed K := (((isCompact_Icc.prod isCompact_univ).inter_right
    (hu.isClosed_compl.preimage hc.continuous)).image continuous_snd).isClosed
  have hb : q (base 0) ∉ K := by
    rintro ⟨⟨t,m⟩,⟨_,h⟩,he⟩
    change m = _ at he
    subst m
    have hl := (ho (q (base 0)) _).mp ⟨t,rfl⟩
    have hv : vert (base 0) 0 = base 0 := by apply ext5 <;> simp [vert,base]
    have h' := unq (gv (base 0) (by simp [base])) (y := act t (q (base 0))) (by rw [hv]; exact hl)
    obtain ⟨s,hs⟩ := h'
    exact h ⟨_,show |vert (base 0) s 0| < 1/4 by norm_num [vert,base],hs⟩
  have cb : Continuous base := (cd5 contDiff_const contDiff_const contDiff_const contDiff_const contDiff_id).continuous
  have ev : ∀ᶠ u in 𝓝[>] (0:ℝ), q (base u) ∉ K :=
    ((qc.comp cb).continuousWithinAt).preimage_mem_nhdsWithin (hk.isOpen_compl.mem_nhds hb)
  have ev' : ∀ᶠ u in 𝓝[>] (0:ℝ), sin u < cos u :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_sin continuous_cos).mem_nhds (by simp))
  have ev2 : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have ev3 : ∀ᶠ u in 𝓝[>] (0:ℝ), u < π := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pi_pos)
  obtain ⟨u,hk',hh,hu',hp⟩ := (ev.and (ev'.and (ev2.and ev3))).exists
  obtain ⟨y,hy,hl⟩ := far u (sin_pos_of_pos_of_lt_pi hu' hp) hh
  obtain ⟨t,ht⟩ := (ho _ _).mpr hl
  have per : Function.Periodic (fun s => act s (q (base u))) 1 := fun s => by simp only [hm,h1]
  apply hk'
  refine ⟨(t-⌊t⌋*1,q (base u)),⟨⟨?_,mem_univ _⟩,?_⟩,rfl⟩
  · constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]
  · change act (t-⌊t⌋*1) (q (base u)) ∉ U
    exact (show act (t-⌊t⌋*1) (q (base u)) = y from (per.sub_int_mul_eq ⌊t⌋).trans ht).symm ▸ hy
end
end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_328117.main := by
  exact ⟨5,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,X,by decide,oriented,fol,noact⟩
