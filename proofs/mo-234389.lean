import OMAStatements.S_mo_234389
open scoped ContDiff Manifold Topology
open Filter OMA.S_mo_234389
namespace Aux
noncomputable section
open IsManifold

section
variable {M V : Type*} [NormedAddCommGroup V] [TopologicalSpace M] [ChartedSpace V M]
abbrev tr (V : Type*) [NormedAddCommGroup V] {M : Type*} [TopologicalSpace M] [ChartedSpace V M] (a b : M) :=
  chartAt V b ∘ (chartAt V a).symm
lemma smooth {K : Type*} [NontriviallyNormedField K] [NormedSpace K V]
    [IsManifold 𝓘(K,V) ∞ M] {a b x : M} (ha : x ∈ (chartAt V a).source)
    (hb : x ∈ (chartAt V b).source) :
    ContDiffAt K ∞ (tr V a b) (chartAt V a x) := by
  have H := (𝓘(K,V)).contDiffOn_extendCoordChange
    (chart_mem_maximalAtlas (I := 𝓘(K,V)) (n := ∞) a) (chart_mem_maximalAtlas b)
  apply H.contDiffAt
  simp [ModelWithCorners.extendCoordChange]
  refine ⟨(chartAt V a).open_target.mem_nhds ((chartAt V a).map_source ha), ?_⟩
  apply (chartAt V a).symm.continuousAt ((chartAt V a).map_source ha) |>.preimage_mem_nhds
  rw [(chartAt V a).left_inv ha]
  exact (chartAt V b).open_source.mem_nhds hb

variable [NormedSpace ℝ V]
def Good (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (M : Type*)
    [TopologicalSpace M] [ChartedSpace V M] : Prop :=
  ∀ {a b x : M}, x ∈ (chartAt V a).source → x ∈ (chartAt V b).source →
    ContDiffAt ℝ ∞ (tr V a b) (chartAt V a x)
lemma coc (G : Good V M) {a b c x : M} (ha : x ∈ (chartAt V a).source)
    (hb : x ∈ (chartAt V b).source) (hc : x ∈ (chartAt V c).source) (v : V) :
    coordinateChange b c x (coordinateChange a b x v) = coordinateChange a c x v := by
  have H := (G hb hc).differentiableAt (by simp)
  rw [← (show tr V a b (chartAt V a x) = chartAt V b x by simp [tr, (chartAt V a).left_inv ha])] at H
  have D := H.hasFDerivAt.comp _ ((G ha hb).differentiableAt (by simp)).hasFDerivAt
  have E : tr V a c =ᶠ[𝓝 (chartAt V a x)] tr V b c ∘ tr V a b := by
    have T := (chartAt V a).symm.continuousAt ((chartAt V a).map_source ha)
    unfold ContinuousAt at T
    rw [(chartAt V a).left_inv ha] at T
    filter_upwards [T.eventually ((chartAt V b).open_source.eventually_mem hb)] with z hz
    simp [tr, (chartAt V b).left_inv hz]
  have F := (D.congr_of_eventuallyEq E).fderiv
  simp only [tr, Function.comp_apply, (chartAt V a).left_inv ha] at F
  unfold coordinateChange
  rw [F]
  rfl
lemma selfC {x a : M} (ha : x ∈ (chartAt V a).source) (v : V) :
    coordinateChange a a x v = v := by
  have H : tr V a a =ᶠ[𝓝 (chartAt V a x)] id := by
    filter_upwards [(chartAt V a).open_target.eventually_mem ((chartAt V a).map_source ha)] with z hz
    exact (chartAt V a).right_inv hz
  change fderiv ℝ (tr V a a) _ v = _
  rw [H.fderiv_eq, fderiv_id]
  rfl
end
variable {E X S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) ∞ S]

lemma app {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : V → W →L[ℝ] E} {f : V → W} {x : V}
    (h : ContDiffAt ℝ 1 A x) (g : ContDiffAt ℝ 1 f x) (v : V) :
    fderiv ℝ (fun z => A z (f z)) x v =
      A x (fderiv ℝ f x v) + fderiv ℝ A x v (f x) := by
  rw [((h.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (g.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma der {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : W → Z} {f : V → W} {x : V}
    (h : ContDiffAt ℝ 1 A (f x)) (g : ContDiffAt ℝ 1 f x) (v : V) :
    fderiv ℝ (A ∘ f) x v = fderiv ℝ A (f x) (fderiv ℝ f x v) := by
  rw [fderiv_comp _ (h.differentiableAt (by simp)) (g.differentiableAt (by simp))]
  rfl

lemma one {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {x : V}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ 1 f x := h.of_le (by simp)

lemma df {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {x : V}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right (by simp)

lemma GS : Good ℂ S := fun ha hb => (smooth (K := ℂ) ha hb).restrict_scalars ℝ
lemma hol {a b x : S} (ha : x ∈ (chartAt ℂ a).source) (hb : x ∈ (chartAt ℂ b).source)
    (v : ℂ) : coordinateChange a b x (Complex.I * v) =
      Complex.I * coordinateChange a b x v := by
  have H := ((smooth (K := ℂ) ha hb).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (tr ℂ a b) _ _ = _ * fderiv ℝ (tr ℂ a b) _ _
  rw [(H.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (tr ℂ a b) (chartAt ℂ a x)) Complex.I v
def lin (J : E → E →L[ℝ] E) (f s : ℂ → E) (x v : ℂ) :=
  fderiv ℝ s x v + J (f x) (fderiv ℝ s x (Complex.I * v)) +
    fderiv ℝ J (f x) (s x) (fderiv ℝ f x (Complex.I * v))

lemma prodD {A : E → E →L[ℝ] E} {f : ℂ → E} {s : ℂ → E} {x : ℂ}
    (h : ContDiffAt ℝ 1 A (f x)) (g : ContDiffAt ℝ 1 f x)
    (k : ContDiffAt ℝ 1 s x) (v : ℂ) :
    fderiv ℝ (fun z => A (f z) (s z)) x v =
      A (f x) (fderiv ℝ s x v) + fderiv ℝ A (f x) (fderiv ℝ f x v) (s x) := by
  exact (app (h.comp x g) k v).trans (by rw [der h g]; rfl)

lemma jd {A J K : E → E →L[ℝ] E} {T : E → E} {y : E}
    (ha : ContDiffAt ℝ 1 A y) (hj : ContDiffAt ℝ 1 J y)
    (hk : ContDiffAt ℝ 1 K (T y)) (ht : ContDiffAt ℝ 1 T y)
    (e : ∀ᶠ z in 𝓝 y, ∀ w, A z (J z w) = K (T z) (A z w)) (v w : E) :
    A y (fderiv ℝ J y v w) + fderiv ℝ A y v (J y w) =
    K (T y) (fderiv ℝ A y v w) + fderiv ℝ K (T y) (fderiv ℝ T y v) (A y w) := by
  have H : (fun z => A z (J z w)) =ᶠ[𝓝 y] fun z => K (T z) (A z w) :=
    e.mono fun z hz => hz w
  have d := congrArg (fun L : E →L[ℝ] E => L v) H.fderiv_eq
  have c : ContDiffAt ℝ 1 (fun _ : E => w) y := contDiffAt_const
  rw [app ha (hj.clm_apply c), show fderiv ℝ (fun z => K (T z) (A z w)) y v = _ from app (hk.comp y ht) (ha.clm_apply c) v,
    app hj c, app ha c, der hk ht] at d
  simpa using d

set_option maxHeartbeats 800000 in
lemma cov {J K : E → E →L[ℝ] E} {T : E → E} {f s F B : ℂ → E}
    {r : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℝ 1 f x) (hs : ContDiffAt ℝ 1 s x)
    (hF : ContDiffAt ℝ 1 F (r x)) (hB : ContDiffAt ℝ 1 B (r x))
    (hr : ContDiffAt ℝ 1 r x) (ht : ContDiffAt ℝ ∞ T (f x))
    (hj : ContDiffAt ℝ 1 J (f x)) (hk : ContDiffAt ℝ 1 K (T (f x)))
    (e : ∀ᶠ z in 𝓝 (f x), ∀ w, fderiv ℝ T z (J z w) = K (T z) (fderiv ℝ T z w))
    (ef : F ∘ r =ᶠ[𝓝 x] T ∘ f)
    (es : B ∘ r =ᶠ[𝓝 x] fun z => fderiv ℝ T (f z) (s z))
    (v : ℂ) (er : fderiv ℝ r x (Complex.I * v) = Complex.I * fderiv ℝ r x v)
    (sq : ∀ w, J (f x) (J (f x) w) = -w) (cr : fderiv ℝ f x (Complex.I * v) = J (f x) (fderiv ℝ f x v)) :
    lin K F B (r x) (fderiv ℝ r x v) = fderiv ℝ T (f x) (lin J f s x v) := by
  have d (w : ℂ) := congrArg (fun L : ℂ →L[ℝ] E => L w) es.fderiv_eq
  have q := congrArg (fun L : ℂ →L[ℝ] E => L (Complex.I * v)) ef.fderiv_eq
  simp only [der hB hr, prodD (one (df ht)) hf hs] at d
  rw [der hF hr, der (one ht) hf] at q
  have m := jd (one (df ht)) hj hk (one ht) e (s x) (fderiv ℝ f x (Complex.I * v))
  have sym := ht.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have jj : J (f x) (fderiv ℝ f x (Complex.I * v)) = - fderiv ℝ f x v := by
    rw [cr, sq]
  rw [jj, map_neg] at m
  unfold lin
  rw [← er, d, d, q, show F (r x) = T (f x) from ef.eq_of_nhds,
    show B (r x) = _ from es.eq_of_nhds, map_add, map_add, map_add, e.self_of_nhds, sym (fderiv ℝ f x v) (s x), sym (fderiv ℝ f x (Complex.I * v)) (s x)]
  rw [show _ = _ from eq_sub_of_add_eq m]
  abel
lemma anti {J : E → E →L[ℝ] E} {f s : ℂ → E} {x : ℂ}
    (hj : ContDiffAt ℝ 1 J (f x))
    (sq : ∀ᶠ z in 𝓝 (f x), ∀ w, J z (J z w) = -w)
    (cr : ∀ v, fderiv ℝ f x (Complex.I * v) = J (f x) (fderiv ℝ f x v))
    (v : ℂ) : lin J f s x v =
      v.re • lin J f s x 1 - v.im • J (f x) (lin J f s x 1) := by
  have H (w : E) : (fun z => J z (J z w)) =ᶠ[𝓝 (f x)] fun _ => -w :=
    sq.mono fun z hz => hz w
  have m (w : E) : J (f x) (fderiv ℝ J (f x) (s x) w) +
      fderiv ℝ J (f x) (s x) (J (f x) w) = 0 := by
    have d := congrArg (fun L : E →L[ℝ] E => L (s x)) (H w).fderiv_eq
    have c : ContDiffAt ℝ 1 (fun _ : E => w) (f x) := contDiffAt_const
    rw [app hj (hj.clm_apply c), app hj c] at d
    simpa using d
  have i : lin J f s x Complex.I = - J (f x) (lin J f s x 1) := by
    unfold lin
    rw [Complex.I_mul_I, mul_one, map_neg, map_neg, map_neg, map_add, map_add,
      sq.self_of_nhds, eq_neg_of_add_eq_zero_left (m _), ← cr, Complex.I_mul_I, map_neg, map_neg, map_neg]
    abel
  have h : v.re • (1 : ℂ) + v.im • Complex.I = v := by simp [Complex.real_smul]
  conv_lhs => rw [← h]
  rw [sub_eq_add_neg, ← smul_neg, ← i]
  simp only [lin, mul_add, mul_smul_comm, map_add, map_smul, smul_add]
  abel

lemma ev {V M : Type*} [NormedAddCommGroup V] [TopologicalSpace M] [ChartedSpace V M]
    {a x : M} (h : x ∈ (chartAt V a).source) {P : M → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ z in 𝓝 (chartAt V a x), P ((chartAt V a).symm z) ∧
      (chartAt V a).symm z ∈ (chartAt V a).source ∧ chartAt V a ((chartAt V a).symm z) = z := by
  have t := (chartAt V a).symm.continuousAt ((chartAt V a).map_source h)
  unfold ContinuousAt at t
  rw [(chartAt V a).left_inv h] at t
  filter_upwards [t.eventually hp, (chartAt V a).open_target.eventually_mem
    ((chartAt V a).map_source h)] with z hz ht
  exact ⟨hz, (chartAt V a).map_target ht, (chartAt V a).right_inv ht⟩

abbrev loc (u : S → X) (a : S) := chartAt E (u a) ∘ u ∘ (chartAt ℂ a).symm
abbrev secn (u : S → X) (a : S) (s : S → E) := localSection (pullbackCoordinates u) a s
variable {J : X → E →L[ℝ] E} {u : S → X}

lemma jf (G : Good E X) {a x : X} (ha : x ∈ (chartAt E a).source) (v : E) :
    targetComplexCoordinates J a (chartAt E a x) (coordinateChange x a x v) =
      coordinateChange x a x (J x v) := by
  simp only [targetComplexCoordinates, (chartAt E a).left_inv ha, ContinuousLinearMap.comp_apply,
    coc G (mem_chart_source E x) ha (mem_chart_source E x), selfC (mem_chart_source E x)]

lemma jc (x : X) : targetComplexCoordinates J x (chartAt E x x) = J x := by
  ext v
  simp only [targetComplexCoordinates, (chartAt E x).left_inv (mem_chart_source E x),
    ContinuousLinearMap.comp_apply, selfC (mem_chart_source E x)]

lemma jsq (G : Good E X) (hj : IsAlmostComplex J) (x : X) :
    ∀ᶠ z in 𝓝 (chartAt E x x), ∀ w, targetComplexCoordinates J x z
      (targetComplexCoordinates J x z w) = -w := by
  filter_upwards [ev (mem_chart_source E x) (eventually_true _)] with z hz
  obtain ⟨_, ha, rfl'⟩ := hz
  intro w
  let y := (chartAt E x).symm z
  have e := coc G ha (mem_chart_source E y) ha w
  rw [selfC ha] at e
  have m := jf (J := J) G ha (coordinateChange x y y w)
  rw [e] at m
  rw [← rfl', m, jf G ha, hj.1, map_neg, e]

lemma jt (G : Good E X) {a x : X} (ha : x ∈ (chartAt E a).source) :
    ∀ᶠ z in 𝓝 (chartAt E x x), ∀ w,
      fderiv ℝ (tr E x a) z (targetComplexCoordinates J x z w) =
        targetComplexCoordinates J a (tr E x a z) (fderiv ℝ (tr E x a) z w) := by
  filter_upwards [ev (mem_chart_source E x) ((chartAt E a).open_source.eventually_mem ha)]
    with z hz
  obtain ⟨hb, hc, he⟩ := hz
  intro w
  let y := (chartAt E x).symm z
  rw [← he, show tr E x a (chartAt E x y) = chartAt E a y by simp [tr, y, (chartAt E x).left_inv hc]]
  change coordinateChange x a y _ = targetComplexCoordinates J a (chartAt E a y) (coordinateChange x a y w)
  unfold y
  simp only [targetComplexCoordinates, (chartAt E x).left_inv hc, (chartAt E a).left_inv hb,
    ContinuousLinearMap.comp_apply, coc G (mem_chart_source E ((chartAt E x).symm z)) hc hb, coc G hc hb (mem_chart_source E ((chartAt E x).symm z))]
omit [NormedSpace ℝ E] [IsManifold 𝓘(ℂ,ℂ) ∞ S] in
lemma leq {a x : S} (ha : x ∈ (chartAt ℂ a).source) :
    loc (E := E) u a (chartAt ℂ a x) = chartAt E (u a) (u x) := by
  simp [loc, (chartAt ℂ a).left_inv ha]
omit [IsManifold 𝓘(ℂ,ℂ) ∞ S] in
lemma seqn {a x : S} (ha : x ∈ (chartAt ℂ a).source) (s : S → E) :
    secn u a s (chartAt ℂ a x) = coordinateChange (u x) (u a) (u x) (s x) := by
  simp [secn, localSection, pullbackCoordinates, (chartAt ℂ a).left_inv ha]

omit [IsManifold 𝓘(ℂ,ℂ) ∞ S] in
lemma germs (G : Good E X) (hu : Continuous u) {a x : S}
    (ha : x ∈ (chartAt ℂ a).source) (hb : u x ∈ (chartAt E (u a)).source) (s : S → E) :
    (loc (E := E) u a ∘ tr ℂ x a =ᶠ[𝓝 (chartAt ℂ x x)] tr E (u x) (u a) ∘ loc u x) ∧
    (secn u a s ∘ tr ℂ x a =ᶠ[𝓝 (chartAt ℂ x x)]
      fun z => fderiv ℝ (tr E (u x) (u a)) (loc u x z) (secn u x s z)) := by
  have H := ev (mem_chart_source ℂ x) (((chartAt ℂ a).open_source.eventually_mem ha).and
    ((hu.continuousAt.eventually ((chartAt E (u a)).open_source.eventually_mem hb)).and
    (hu.continuousAt.eventually ((chartAt E (u x)).open_source.eventually_mem (mem_chart_source E (u x))))))
  constructor
  · filter_upwards [H] with z hz
    simp [loc, tr, (chartAt ℂ a).left_inv hz.1.1, (chartAt E (u x)).left_inv hz.1.2.2]
  · filter_upwards [H] with z hz
    simp only [Function.comp_apply, tr, loc, secn, localSection, pullbackCoordinates,
      (chartAt ℂ a).left_inv hz.1.1]
    exact (coc G (mem_chart_source E _) hz.1.2.2 hz.1.2.1 _).symm

lemma transD (G : Good E X) (hu : IsPseudoHolomorphic J u) {a x : S}
    (ha : x ∈ (chartAt ℂ a).source) (hb : u x ∈ (chartAt E (u a)).source)
    (h : ContDiffAt ℝ 1 (loc (E := E) u a) (chartAt ℂ a x)) (v : ℂ) :
    fderiv ℝ (loc (E := E) u a) (chartAt ℂ a x) (coordinateChange x a x v) =
      coordinateChange (u x) (u a) (u x) (mapDerivative u x v) := by
  have hx := mem_chart_source ℂ x
  have r : tr ℂ x a (chartAt ℂ x x) = chartAt ℂ a x := by simp [tr, (chartAt ℂ x).left_inv hx]
  have t := G (mem_chart_source E (u x)) hb
  rw [← leq (u := u) hx] at t
  rw [← r] at h
  have d := congrArg (fun L : ℂ →L[ℝ] E => L v) (germs G hu.1 ha hb 0).1.fderiv_eq
  rw [der h (one (GS hx ha)), der (one t) (one (hu.2 x).1), r, leq hx] at d
  exact d
lemma centered (s : S → E) (x : S) :
    mapDolbeault u J s x = (2 : ℝ)⁻¹ • lin (targetComplexCoordinates J (u x))
      (loc u x) (secn u x s) (chartAt ℂ x x) 1 := by
  simp only [lin, leq (mem_chart_source ℂ x), jc, seqn (mem_chart_source ℂ x),
    selfC (mem_chart_source E (u x)), mul_one]
  rfl

set_option maxHeartbeats 1200000 in
lemma localD (G : Good E X) (hj : IsAlmostComplex J) (hu : IsPseudoHolomorphic J u)
    {s : S → E} (hs : s ∈ smoothSections (pullbackCoordinates u)) (a : S) :
    localSection (formCoordinates (pullbackCoordinates u) (J ∘ u)) a (mapDolbeault u J s)
      =ᶠ[𝓝 (chartAt ℂ a a)] fun z => (2 : ℝ)⁻¹ • lin (targetComplexCoordinates J (u a))
        (loc u a) (secn u a s) z 1 := by
  have H := (hu.2 a).1
  have K := (one (hj.2 (u a))).eventually (by simp)
  have L := H.continuousAt
  change Tendsto (loc (E := E) u a) _ (𝓝 (loc u a (chartAt ℂ a a))) at L
  rw [leq (mem_chart_source ℂ a)] at L
  filter_upwards [ev (mem_chart_source ℂ a) (hu.1.continuousAt.eventually
    ((chartAt E (u a)).open_source.eventually_mem (mem_chart_source E (u a)))),
    (one H).eventually (by simp), (one (hs a)).eventually (by simp), L.eventually K]
    with z hz hF hB hk
  let x := (chartAt ℂ a).symm z
  have ha : x ∈ (chartAt ℂ a).source := hz.2.1
  have hb : u x ∈ (chartAt E (u a)).source := hz.1
  have hx := mem_chart_source ℂ x
  have hy := mem_chart_source E (u x)
  have r : tr ℂ x a (chartAt ℂ x x) = z := by
    simp only [tr, Function.comp_apply, (chartAt ℂ x).left_inv hx]
    exact hz.2.2
  obtain ⟨ef, es⟩ := germs G hu.1 ha hb s
  rw [← r] at hF hB
  have eq : loc (E := E) u x (chartAt ℂ x x) = chartAt E (u x) (u x) := leq hx
  have t := G hy hb
  have j := hj.2 (u x)
  have e := jt (J := J) G hb
  have q := jsq G hj (u x)
  rw [← eq] at t j e q
  rw [← r, show loc (E := E) u a (tr ℂ x a (chartAt ℂ x x)) = _ from ef.eq_of_nhds] at hk
  let w := coordinateChange a x x (1 : ℂ)
  have cr (v : ℂ) : fderiv ℝ (loc (E := E) u x) (chartAt ℂ x x) (Complex.I * v) =
      targetComplexCoordinates J (u x) (loc u x (chartAt ℂ x x))
        (fderiv ℝ (loc u x) (chartAt ℂ x x) v) := by
    rw [eq, jc]
    exact (hu.2 x).2 v
  have fx : ContDiffAt ℝ ∞ (loc (E := E) u x) (chartAt ℂ x x) := (hu.2 x).1
  have d := cov (one fx) (one (hs x)) hF hB (one (GS hx ha)) t (one j) hk e ef es
    w (hol hx ha w) q.self_of_nhds (cr w)
  have inv : fderiv ℝ (tr ℂ x a) (chartAt ℂ x x) w = 1 :=
    (coc GS ha hx ha 1).trans (selfC ha 1)
  rw [inv, r, anti (one j) q cr w, eq, jc] at d
  change coordinateChange (u x) (u a) (u x)
    (w.re • mapDolbeault u J s x - w.im • J (u x) (mapDolbeault u J s x)) = _
  rw [centered, d, map_smul, smul_comm w.re, smul_comm w.im, ← smul_sub, map_smul]
  rfl
lemma smoothD (G : Good E X) (hj : IsAlmostComplex J) (hu : IsPseudoHolomorphic J u)
    {s : S → E} (hs : s ∈ smoothSections (pullbackCoordinates u)) :
    mapDolbeault u J s ∈ smoothSections (formCoordinates (pullbackCoordinates u) (J ∘ u)) := by
  intro a
  have f : ContDiffAt ℝ ∞ (loc (E := E) u a) (chartAt ℂ a a) := (hu.2 a).1
  have j := hj.2 (u a)
  rw [← leq (u := u) (mem_chart_source ℂ a)] at j
  apply ContDiffAt.congr_of_eventuallyEq _ (localD G hj hu hs a)
  exact ((((df (hs a)).clm_apply contDiffAt_const).add
    ((j.comp _ f).clm_apply ((df (hs a)).clm_apply contDiffAt_const))).add
      ((((df j).comp _ f).clm_apply (hs a)).clm_apply
        ((df f).clm_apply contDiffAt_const))).const_smul _

lemma ti (v : ℂ) : timesI v = Complex.I * v := by
  simp [timesI, Complex.real_smul]
  apply Complex.ext <;> simp

omit [IsManifold 𝓘(ℂ,ℂ) ∞ S] in
lemma crI (hu : IsPseudoHolomorphic J u) (x : S) (v w : ℂ) :
    mapDerivative (E := E) u x (w.re • v - w.im • timesI v) =
      w.re • mapDerivative u x v - w.im • J (u x) (mapDerivative u x v) := by
  rw [ti, map_sub, map_smul, map_smul, (hu.2 x).2]

lemma nearD (G : Good E X) (hu : IsPseudoHolomorphic J u) (a : S) :
    ∀ᶠ z in 𝓝 (chartAt ℂ a a), let x := (chartAt ℂ a).symm z;
      (∀ v : ℂ, fderiv ℝ (loc (E := E) u a) z (coordinateChange x a x v) =
        coordinateChange (u x) (u a) (u x) (mapDerivative u x v)) ∧
      (∀ v : ℂ, fderiv ℝ (loc (E := E) u a) z (Complex.I * v) =
        targetComplexCoordinates J (u a) (loc u a z) (fderiv ℝ (loc u a) z v)) := by
  filter_upwards [ev (mem_chart_source ℂ a) (hu.1.continuousAt.eventually
    ((chartAt E (u a)).open_source.eventually_mem (mem_chart_source E (u a)))),
    (one (hu.2 a).1).eventually (by simp)] with z hz h
  let x := (chartAt ℂ a).symm z
  have ha : x ∈ (chartAt ℂ a).source := hz.2.1
  have hb : u x ∈ (chartAt E (u a)).source := hz.1
  rw [← hz.2.2] at h
  have d := transD G hu ha hb h
  refine ⟨by rw [show chartAt ℂ a x = z from hz.2.2] at d; exact d, ?_⟩
  intro v
  obtain ⟨w, rfl⟩ : ∃ w, coordinateChange x a x w = v :=
    ⟨coordinateChange a x x v, (coc GS ha (mem_chart_source ℂ x) ha v).trans (selfC ha v)⟩
  rw [show z = chartAt ℂ a x from hz.2.2.symm, ← hol (mem_chart_source ℂ x) ha, d, d,
    leq ha, jf G hb, (hu.2 x).2]
lemma push (G : Good E X) (hu : IsPseudoHolomorphic J u) (a : S) (v : S → ℂ) :
    secn u a (fun x => mapDerivative (E := E) u x (v x)) =ᶠ[𝓝 (chartAt ℂ a a)]
      fun z => fderiv ℝ (loc (E := E) u a) z (localSection tangentCoordinates a v z) :=
  (nearD G hu a).mono fun _ hz => (hz.1 _).symm

lemma pushA (G : Good E X) (hu : IsPseudoHolomorphic J u) {v : S → ℂ}
    (hv : v ∈ smoothSections tangentCoordinates) :
    (fun x => mapDerivative (E := E) u x (v x)) ∈ smoothSections (pullbackCoordinates u) :=
  fun a => ((df (hu.2 a).1).clm_apply (hv a)).congr_of_eventuallyEq (push G hu a v)

lemma pushB (G : Good E X) (hu : IsPseudoHolomorphic J u) {v : S → ℂ}
    (hv : v ∈ smoothSections (formCoordinates tangentCoordinates (fun _ => timesI))) :
    (fun x => mapDerivative (E := E) u x (v x)) ∈
      smoothSections (formCoordinates (pullbackCoordinates u) (J ∘ u)) := by
  intro a
  apply ((df (hu.2 a).1).clm_apply (hv a)).congr_of_eventuallyEq
  filter_upwards [nearD G hu a] with z hz
  simp only [localSection, formCoordinates, ContinuousLinearMap.comp_apply, tangentCoordinates,
    pullbackCoordinates, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, ← crI hu]
  exact (hz.1 _).symm

lemma commuteAux {f : ℂ → E} {K : E → E →L[ℝ] E} {s : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (hk : ContDiffAt ℝ ∞ K (f x)) (hs : ContDiffAt ℝ ∞ s x)
    (cr : ∀ᶠ z in 𝓝 x, ∀ v, fderiv ℝ f z (Complex.I * v) =
      K (f z) (fderiv ℝ f z v)) :
    lin K f (fun z => fderiv ℝ f z (s z)) x 1 =
      fderiv ℝ f x (fderiv ℝ s x 1 + Complex.I * fderiv ℝ s x Complex.I) := by
  have H : (fun z => K (f z) (fderiv ℝ f z Complex.I)) =ᶠ[𝓝 x]
      fun z => fderiv ℝ f z (-1) := by
    filter_upwards [cr] with z hz
    rw [← hz, Complex.I_mul_I]
  have d := congrArg (fun L : ℂ →L[ℝ] E => L (s x)) H.fderiv_eq
  have c (w : ℂ) : ContDiffAt ℝ 1 (fun _ : ℂ => w) x := contDiffAt_const
  have g := one (df hf)
  rw [prodD (one hk) (one hf) (g.clm_apply (c _)), app g (c _), app g (c _)] at d
  simp only [fderiv_const_apply, zero_apply, map_zero, zero_add, map_neg] at d
  have sym := hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  unfold lin
  rw [mul_one, app g (one hs), app g (one hs), map_add, map_add, cr.self_of_nhds,
    sym 1 (s x), sym Complex.I (s x), eq_sub_of_add_eq' d]
  abel

lemma commute (G : Good E X) (hj : IsAlmostComplex J) (hu : IsPseudoHolomorphic J u)
    {v : S → ℂ} (hv : v ∈ smoothSections tangentCoordinates) (x : S) :
    mapDolbeault u J (fun y => mapDerivative u y (v y)) x =
      mapDerivative u x (domainDolbeault v x) := by
  have k := hj.2 (u x)
  rw [← leq (u := u) (mem_chart_source ℂ x)] at k
  have d := commuteAux (hu.2 x).1 k (hv x) ((nearD G hu x).mono fun _ h => h.2)
  have e := push G hu x v
  rw [centered, domainDolbeault, map_smul]
  congr 1
  unfold lin
  rw [e.fderiv_eq, e.eq_of_nhds]
  exact d
lemma ji (a : S) :
    targetComplexCoordinates (fun _ : S => timesI) a =ᶠ[𝓝 (chartAt ℂ a a)] fun _ => timesI := by
  filter_upwards [ev (mem_chart_source ℂ a) (eventually_true _)] with z hz
  let x := (chartAt ℂ a).symm z
  have ha : x ∈ (chartAt ℂ a).source := hz.2.1
  have hx := mem_chart_source ℂ x
  ext v
  change coordinateChange x a x (timesI (coordinateChange a x x v)) = timesI v
  rw [ti, hol hx ha, coc GS ha hx ha, selfC ha, ti]

lemma idJ : IsAlmostComplex (fun _ : S => timesI) := by
  refine ⟨fun x v => ?_, fun x => contDiffAt_const.congr_of_eventuallyEq (ji x)⟩
  rw [ti, ti, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

lemma idU : IsPseudoHolomorphic (fun _ : S => timesI) id := by
  refine ⟨continuous_id, fun x => ⟨GS (mem_chart_source ℂ x) (mem_chart_source ℂ x), fun v => ?_⟩⟩
  rw [ti]
  exact hol (mem_chart_source ℂ x) (mem_chart_source ℂ x) v

lemma domEq (v : S → ℂ) : domainDolbeault v = mapDolbeault id (fun _ => timesI) v := by
  funext x
  simp only [mapDolbeault, id_eq, (ji x).fderiv_eq, fderiv_const_apply, zero_apply,
    add_zero, ti]
  rfl

def bar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℝ)⁻¹ • (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

lemma localBar {v : S → ℂ} (hv : v ∈ smoothSections tangentCoordinates) (a : S) :
    localSection (formCoordinates tangentCoordinates (fun _ => timesI)) a (domainDolbeault v)
      =ᶠ[𝓝 (chartAt ℂ a a)] bar (localSection tangentCoordinates a v) := by
  rw [domEq]
  refine (localD GS idJ idU (s := v) hv a).trans ?_
  have h : loc (E := ℂ) id a =ᶠ[𝓝 (chartAt ℂ a a)] id := by
    filter_upwards [ev (mem_chart_source ℂ a) (eventually_true _)] with z hz
    exact hz.2.2
  filter_upwards [h, ji a, (ji a).eventuallyEq_nhds] with z hz hj hd
  change loc (E := ℂ) id a z = z at hz
  simp only [lin, id_eq, hz, hj, hd.fderiv_eq, fderiv_const_apply,
    zero_apply, add_zero, ti, mul_one]
  rfl
lemma barSmooth {f : ℂ → ℂ} {x : ℂ} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (bar f) x :=
  (((df h).clm_apply contDiffAt_const).add
    (contDiffAt_const.mul ((df h).clm_apply contDiffAt_const))).const_smul _

lemma barMul {f : ℂ → ℂ} {x : ℂ} (h : ContDiffAt ℝ ∞ f x) :
    bar (fun z => (z - x) * f z) =ᶠ[𝓝 x] fun z => (z - x) * bar f z := by
  filter_upwards [(one h).eventually (by simp)] with z hz
  have t := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).mul
    (hz.differentiableAt (by simp)).hasFDerivAt
  have e : fderiv ℝ (fun y => (y - x) * f y) z = _ := t.fderiv
  simp only [bar, e, id_eq, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Complex.real_smul]
  ring_nf
  simp [Complex.I_sq]

lemma twist {k : ℕ} {p : Fin k → S} {v : S → ℂ}
    (hv : v ∈ twistedSections p tangentCoordinates) :
    domainDolbeault v ∈ twistedSections p (formCoordinates tangentCoordinates (fun _ => timesI)) := by
  constructor
  · intro a
    exact (barSmooth (hv.1 a)).congr_of_eventuallyEq (localBar hv.1 a)
  intro i
  obtain ⟨f, hf, he⟩ := hv.2 i
  refine ⟨bar f, barSmooth hf, (localBar hv.1 _).trans (EventuallyEq.trans ?_ (barMul hf))⟩
  filter_upwards [EventuallyEq.eventuallyEq_nhds he] with z hz
  simp only [bar, hz.fderiv_eq]

omit [IsManifold 𝓘(ℂ,ℂ) ∞ S] in
lemma plus {s t : S → E} (hs : s ∈ smoothSections (pullbackCoordinates u))
    (ht : t ∈ smoothSections (pullbackCoordinates u)) :
    mapDolbeault u J (s + t) = mapDolbeault u J s + mapDolbeault u J t := by
  funext x
  have e : secn u x (s + t) = secn u x s + secn u x t := by
    funext z
    simp [secn, localSection]
  unfold secn at e
  simp only [mapDolbeault, Pi.add_apply, e, fderiv_add ((hs x).differentiableAt (by simp))
    ((ht x).differentiableAt (by simp)), add_apply, map_add, smul_add]
  abel

omit [IsManifold 𝓘(ℂ,ℂ) ∞ S] in
lemma scale (s : S → E) (r : ℝ) :
    mapDolbeault u J (r • s) = r • mapDolbeault u J s := by
  funext x
  have e : secn u x (r • s) = r • secn u x s := by
    funext z
    simp [secn, localSection]
  unfold secn at e
  simp only [mapDolbeault, Pi.smul_apply, e, fderiv_const_smul_field,
    smul_apply, map_smul, ← smul_add]
  rw [smul_comm]

def Dmap (G : Good E X) (hj : IsAlmostComplex J) (hu : IsPseudoHolomorphic J u) :
    smoothSections (pullbackCoordinates (E := E) u) →ₗ[ℝ]
    smoothSections (formCoordinates (pullbackCoordinates u) (J ∘ u)) where
  toFun s := ⟨_, smoothD G hj hu s.property⟩
  map_add' s t := Subtype.ext (plus (u := u) (J := J) s.property t.property)
  map_smul' r s := Subtype.ext (scale (u := u) (J := J) s.val r)

def dmap {k : ℕ} (p : Fin k → S) :
    twistedSections p tangentCoordinates →ₗ[ℝ]
      twistedSections p (formCoordinates tangentCoordinates (fun _ => timesI)) where
  toFun v := ⟨_, twist v.property⟩
  map_add' s t := by
    apply Subtype.ext
    change domainDolbeault (s.val + t.val) = domainDolbeault s.val + domainDolbeault t.val
    rw [domEq, domEq, domEq]
    exact plus s.property.1 t.property.1
  map_smul' r s := by
    apply Subtype.ext
    change domainDolbeault (r • s.val) = r • domainDolbeault s.val
    rw [domEq, domEq]
    exact scale _ _

def post (u : S → X) (P : Submodule ℝ (S → ℂ)) (U : Submodule ℝ (S → E))
    (h : ∀ v : P, (fun x => mapDerivative u x (v.val x)) ∈ U) :
    P →ₗ[ℝ] U where
  toFun v := ⟨_, h v⟩
  map_add' v w := Subtype.ext (funext fun x => map_add (mapDerivative u x) (v.val x) (w.val x))
  map_smul' r v := Subtype.ext (funext fun x => map_smul (mapDerivative u x) r (v.val x))

section
open LinearMap
variable {P Q U W : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

lemma zeroQ (M : Submodule ℝ U) (x : U) : M.mkQ x = 0 ↔ x ∈ M :=
  Submodule.Quotient.mk_eq_zero M

set_option maxHeartbeats 1500000 in
lemma algebra (d : P →ₗ[ℝ] Q) (D : U →ₗ[ℝ] W) (a : P →ₗ[ℝ] U) (b : Q →ₗ[ℝ] W)
    (comm : ∀ v, D (a v) = b (d v)) (inj : ∀ v, d v = 0 → v = 0) :
    HasDeformationExactSequence d D a b := by
  let T := D.comp (fst ℝ U Q) - b.comp (snd ℝ U Q)
  let C := LinearMap.ker T
  let B := (range (a.prod d)).comap C.subtype
  have cyc (z : C) : D z.val.1 = b z.val.2 := sub_eq_zero.mp z.property
  let i : LinearMap.ker D →ₗ[ℝ] C := ((LinearMap.ker D).subtype.prod
    (0 : LinearMap.ker D →ₗ[ℝ] Q)).codRestrict C
    (fun s => show D s.val - b 0 = 0 by rw [map_zero, sub_zero]; exact s.property)
  let f := B.mkQ.comp i
  let g := B.liftQ ((range d).mkQ.comp ((snd ℝ U Q).comp C.subtype)) (by
    intro z hz
    obtain ⟨v, hv⟩ := hz
    exact (zeroQ _ z.val.2).mpr ⟨v, congrArg Prod.snd hv⟩)
  let h := (range d).liftQ ((range D).mkQ.comp b) (by
    rintro _ ⟨v, rfl⟩
    exact (zeroQ _ _).mpr ⟨a v, comm v⟩)
  let j := (range D).liftQ (range T).mkQ (by
    rintro _ ⟨u, rfl⟩
    exact (zeroQ _ _).mpr ⟨(u, 0), show D u - b 0 = D u by simp⟩)
  refine ⟨LinearMap.ext comm, f, g, h, j, fun s => ⟨i s, rfl, rfl⟩,
    fun z => rfl, fun η => rfl, fun ξ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    obtain ⟨v, hv⟩ := (zeroQ B (i s)).mp hs
    have e : d v = 0 := congrArg Prod.snd hv
    have l : a v = s.val := congrArg Prod.fst hv
    rw [inj v e, map_zero] at l
    exact Subtype.ext l.symm
  · intro y
    constructor
    · obtain ⟨z, rfl⟩ := B.mkQ_surjective y
      intro hz
      obtain ⟨v, hv⟩ := (zeroQ (range d) z.val.2).mp hz
      let s : LinearMap.ker D := ⟨z.val.1 - a v, by
        change D (z.val.1 - a v) = 0
        rw [map_sub, cyc, comm, hv, sub_self]⟩
      refine ⟨s, Eq.symm (sub_eq_zero.mp ?_)⟩
      change B.mkQ z - B.mkQ (i s) = 0
      rw [← map_sub, zeroQ]
      refine ⟨v, ?_⟩
      change (a v, d v) = z.val - (z.val.1 - a v, (0 : Q))
      ext <;> simp [hv]
    · rintro ⟨s, rfl⟩
      exact map_zero (range d).mkQ
  · intro y
    constructor
    · obtain ⟨q, rfl⟩ := (range d).mkQ_surjective y
      intro hq
      obtain ⟨u, hu⟩ := (zeroQ (range D) (b q)).mp hq
      exact ⟨B.mkQ ⟨(u,q), sub_eq_zero.mpr hu⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := B.mkQ_surjective z
      exact (zeroQ (range D) (b x.val.2)).mpr ⟨_, cyc x⟩
  · intro y
    constructor
    · obtain ⟨w, rfl⟩ := (range D).mkQ_surjective y
      intro hw
      obtain ⟨⟨u,q⟩, rfl⟩ := (zeroQ (range T) w).mp hw
      refine ⟨(range d).mkQ (-q), ?_⟩
      change (range D).mkQ (b (-q)) = (range D).mkQ (D u - b q)
      rw [map_neg, map_sub, (zeroQ _ _).mpr (show D u ∈ range D from ⟨u,rfl⟩), zero_sub]
      exact map_neg _ _
    · rintro ⟨z, rfl⟩
      obtain ⟨q, rfl⟩ := (range d).mkQ_surjective z
      exact (zeroQ (range T) (b q)).mpr ⟨(0,-q), show D 0 - b (-q) = b q by simp⟩
  · intro y
    obtain ⟨w, rfl⟩ := (range T).mkQ_surjective y
    exact ⟨(range D).mkQ w, rfl⟩
end
end
end Aux

open Aux

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_234389.main := by
  intro S X E _ _ _ _ _ _ _ _ _ _ _ _ _ _ k p J u _ stable hj hu
  have G : Good E X := fun ha hb => Aux.smooth (K := ℝ) ha hb
  let a := post u (twistedSections p tangentCoordinates) (smoothSections (pullbackCoordinates u))
    (fun v => pushA G hu v.property.1)
  let b := post u (twistedSections p (formCoordinates tangentCoordinates (fun _ => timesI)))
    (smoothSections (formCoordinates (pullbackCoordinates u) (J ∘ u)))
    (fun v => pushB G hu v.property.1)
  refine ⟨dmap p, Dmap G hj hu, a, b, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, Aux.algebra _ _ _ _ ?_ ?_⟩
  · intro v
    exact Subtype.ext (funext (Aux.commute G hj hu v.property.1))
  · intro v hv
    apply stable v
    intro x
    exact congrFun (congrArg Subtype.val hv) x
