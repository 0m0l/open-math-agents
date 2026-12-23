import OMAStatements.S_mo_334732

/- Crux. For every smooth real function f on C × C, if for every z : C
   the range of w ↦ f (z,w) is bounded and for every z w : C its vertical
   i ∂ ∂̄ evaluated on (0,1), (0,i) at (z,w) vanishes, then for every
   z w₁ w₂ : C one has f (z,w₁) = f (z,w₂). We use the same statement
   with each factor coordinatized as Fin 1 → C. -/

open scoped Manifold ContDiff Topology
open Set Filter Function ContinuousAlternatingMap InnerProductSpace
open OMA.S_mo_334732

namespace Mo334732

noncomputable section

private abbrev V := ComplexSpace 1
private abbrev W := V × V

private def line : ℂ ≃L[ℂ] V := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm

private theorem structure_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (v : E) :
    complexStructure v = Complex.I • v := rfl

private def second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x a b : E) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ f y b) x a

private theorem ext_one_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E [⋀^Fin 1]→L[ℝ] ℝ} {x : E} (hg : DifferentiableAt ℝ g x)
    (a b : E) :
    extDeriv g x ![a, b] =
      fderiv ℝ (fun y ↦ g y ![b]) x a - fderiv ℝ (fun y ↦ g y ![a]) x b := by
  rw [extDeriv_apply hg, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth ![a,b] = ![b] := by
    funext i
    fin_cases i
    rfl
  have h1 : (1 : Fin 2).removeNth ![a,b] = ![a] := by
    funext i
    fin_cases i
    rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

private theorem ddbar_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    iDelDelBar f x ![a,b] =
      -(1 / 2 : ℝ) * (second f x a (complexStructure b) - second f x b (complexStructure a)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : DifferentiableAt ℝ
      (fun v ↦ ofSubsingleton ℝ E ℝ (0 : Fin 1) ((fderiv ℝ f v).comp complexStructure)) x := by
    change DifferentiableAt ℝ
      ((ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv ∘
        (fun v ↦ (fderiv ℝ f v).comp complexStructure)) x
    have h : DifferentiableAt ℝ
        (fun v ↦ (fderiv ℝ f v).comp (complexStructure : E →L[ℝ] E)) x :=
      (((ContinuousLinearMap.compL ℝ E E ℝ).flip complexStructure).differentiableAt.comp x hd)
    let e := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
    exact e.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x h
  rw [iDelDelBar, ContinuousAlternatingMap.smul_apply, ext_one_apply he]
  rfl

private theorem second_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (c : F)
    {f : F → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f (A x + c)) (a b : E) :
    second (fun y ↦ f (A y + c)) x a b = second f (A x + c) (A a) (A b) := by
  let L : E → F := fun y ↦ A y + c
  have hL : ∀ y, HasFDerivAt L A y := fun y ↦ A.hasFDerivAt.add_const c
  have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f (L y) :=
    (show ContinuousAt L x from (hL x).continuousAt).eventually
      ((hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by norm_num))
  have hEq :
      (fun y ↦ fderiv ℝ (fun t ↦ f (L t)) y b) =ᶠ[𝓝 x]
        ((fun t ↦ fderiv ℝ f t (A b)) ∘ L) := by
    filter_upwards [hd] with y hy
    exact congrArg (fun D : E →L[ℝ] ℝ ↦ D b)
      ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (hL y)).fderiv
  have hdf : DifferentiableAt ℝ (fun t ↦ fderiv ℝ f t (A b)) (L x) := by
    have h : DifferentiableAt ℝ (fderiv ℝ f) (L x) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    fun_prop
  unfold second
  rw [hEq.fderiv_eq, fderiv_comp x hdf (hL x).differentiableAt, (hL x).fderiv]
  rfl

private theorem ddbar_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (A : E →L[ℂ] F) (c : F) {f : F → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f (A x + c)) (a b : E) :
    iDelDelBar (fun y ↦ f (A y + c)) x ![a,b] =
      iDelDelBar f (A x + c) ![A a, A b] := by
  have hL : ContDiffAt ℝ 2 (fun y ↦ A y + c) x := by
    change ContDiffAt ℝ 2 (fun y ↦ A.restrictScalars ℝ y + c) x
    fun_prop
  change iDelDelBar (f ∘ fun y ↦ A y + c) x ![a,b] = _
  rw [ddbar_apply (hf.comp x hL), ddbar_apply hf]
  change -(1 / 2 : ℝ) *
      (second (fun y ↦ f (A.restrictScalars ℝ y + c)) x a (complexStructure b) -
       second (fun y ↦ f (A.restrictScalars ℝ y + c)) x b (complexStructure a)) = _
  rw [second_affine _ _ hf, second_affine _ _ hf]
  simp [structure_apply]

private theorem ddbar_laplacian {f : ℂ → ℝ} {x : ℂ}
    (hf : ContDiffAt ℝ 2 f x) :
    iDelDelBar f x ![1, Complex.I] = (1 / 2 : ℝ) * Laplacian.laplacian f x := by
  rw [ddbar_apply hf, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h : complexStructure Complex.I = (-1 : ℂ) := by
    simp [structure_apply, smul_eq_mul, Complex.I_mul_I]
  have h' : complexStructure (1 : ℂ) = Complex.I := by
    simp [structure_apply, smul_eq_mul]
  rw [h, h']
  have hs (a b : ℂ) :
      second f x a b = fderiv ℝ (fderiv ℝ f) x a b := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    unfold second
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  simp [hs, map_neg]
  ring

private def vertical : ℂ →L[ℂ] W :=
  (ContinuousLinearMap.inr ℂ V V).comp line.toContinuousLinearMap

private theorem bounded_vertical_constant (f : W → ℝ) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ z : V, Bornology.IsBounded (range (fun w : ℂ ↦ f (z, line w))))
    (hz : ∀ x : W, iDelDelBar f x ![vertical 1, vertical Complex.I] = 0) :
    ∀ (z w₁ w₂ : V), f (z,w₁) = f (z,w₂) := by
  intro z w₁ w₂
  let g : ℂ → ℝ := fun w ↦ f (z, line w)
  have hA : ∀ w, vertical w + (z, 0) = (z, line w) := by
    intro w
    change (0, line w) + (z, 0) = _
    simp
  have htwo : (2 : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hgs : ContDiff ℝ ∞ g := by
    have h : ContDiff ℝ ∞ (fun w ↦ vertical.restrictScalars ℝ w + (z, 0)) := by fun_prop
    have hc := hf.comp h
    change ContDiff ℝ ∞ (fun w ↦ f (vertical w + (z, 0))) at hc
    simpa only [g, hA] using hc
  have hh : InnerProductSpace.HarmonicOnNhd g univ := by
    intro w _
    refine ⟨(hgs.of_le htwo).contDiffAt, Filter.Eventually.of_forall fun t ↦ ?_⟩
    have he := ddbar_affine vertical (z, 0) (f := f) (x := t)
      ((hf.of_le htwo).contDiffAt) (1 : ℂ) Complex.I
    simp only [hA, hz] at he
    change Laplacian.laplacian g t = 0
    rw [ddbar_laplacian ((hgs.of_le htwo).contDiffAt)] at he
    linarith
  have hc := InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant g hh (hb z)
    (line.symm w₁) (line.symm w₂)
  simpa [g] using hc

universe u

private abbrev Circle := AddCircle (1 : ℝ)
private abbrev Torus : Type u := ULift.{u} (Circle × Circle)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def realLine : V ≃L[ℝ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ

private def realCoord : V ≃L[ℝ] ℝ × ℝ :=
  realLine.trans Complex.equivRealProdCLM

private def quotient : V →+ Torus.{u} where
  toFun v := ⟨(↑(realCoord v).1, ↑(realCoord v).2)⟩
  map_zero' := by
    apply ULift.down_injective
    change ((↑(realCoord 0).1, ↑(realCoord 0).2) : Circle × Circle) = 0
    rw [realCoord.map_zero]
    rfl
  map_add' v w := by
    apply ULift.down_injective
    change ((↑(realCoord (v + w)).1, ↑(realCoord (v + w)).2) : Circle × Circle) =
      ((↑(realCoord v).1, ↑(realCoord v).2) : Circle × Circle) +
        ((↑(realCoord w).1, ↑(realCoord w).2) : Circle × Circle)
    rw [realCoord.map_add]
    rfl

private theorem quotient_surjective : Surjective quotient.{u} := by
  rintro ⟨⟨u, v⟩⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨w, hw⟩ := realCoord.surjective (a,b)
  refine ⟨w, ULift.down_injective ?_⟩
  change ((↑(realCoord w).1, ↑(realCoord w).2) : Circle × Circle) = _
  rw [hw]

private theorem quotient_local : IsLocalHomeomorph quotient.{u} := by
  let q : ℝ → Circle := (↑)
  have hq : IsLocalHomeomorph q := AddCircle.isLocalHomeomorph_coe _
  have hp : IsLocalHomeomorph (fun v : ℝ × ℝ ↦ (q v.1, q v.2)) := by
    intro v
    obtain ⟨e, he, hqe⟩ := hq v.1
    obtain ⟨e', he', hqe'⟩ := hq v.2
    refine ⟨e.prod e', ⟨he, he'⟩, ?_⟩
    funext x
    exact Prod.ext (congrFun hqe _) (congrFun hqe' _)
  exact Homeomorph.ulift.symm.isLocalHomeomorph.comp
    (hp.comp realCoord.toHomeomorph.isLocalHomeomorph)

private theorem quotient_continuous : Continuous quotient.{u} := quotient_local.continuous

private def repr (p : Torus.{u}) : V := (quotient_surjective p).choose

private theorem quotient_repr (p : Torus.{u}) : quotient (repr p) = p :=
  (quotient_surjective p).choose_spec

private def torusChart (p : Torus.{u}) : OpenPartialHomeomorph Torus.{u} V :=
  ((quotient_local (repr p)).choose).symm

private theorem torusChart_symm (p : Torus.{u}) : ⇑(torusChart p).symm = quotient :=
  (quotient_local (repr p)).choose_spec.2.symm

private theorem torusChart_mem (p : Torus.{u}) : p ∈ (torusChart p).source := by
  have h := (quotient_local (repr p)).choose_spec.1
  have H := ((torusChart p).symm).map_source h
  rw [torusChart_symm] at H
  change p ∈ (torusChart p).symm.target
  simpa only [quotient_repr] using H

local instance torusCharted : ChartedSpace V Torus.{u} where
  atlas := range torusChart
  chartAt := torusChart
  mem_chart_source := torusChart_mem
  chart_mem_atlas p := mem_range_self p

private theorem torus_chart_affine (p : Torus.{u}) (x : V)
    (hx : quotient x ∈ (torusChart p).source) :
    (torusChart p ∘ quotient) =ᶠ[𝓝 x] (fun y ↦ y + (torusChart p (quotient x) - x)) := by
  let e := torusChart p
  let c := e (quotient x) - x
  have hxc : x + c = e (quotient x) := by dsimp [c]; abel
  have htarget : e (quotient x) ∈ e.target := e.map_source hx
  have hc : quotient.{u} c = 0 := by
    have he := e.left_inv hx
    change (torusChart p).symm (torusChart p (quotient x)) = quotient x at he
    rw [torusChart_symm] at he
    change quotient.{u} (torusChart p (quotient x) - x) = 0
    rw [quotient.map_sub, he, sub_self]
  have h1 : ∀ᶠ y in 𝓝 x, quotient y ∈ e.source :=
    quotient_continuous.continuousAt (e.open_source.mem_nhds hx)
  have h2 : ∀ᶠ y in 𝓝 x, y + c ∈ e.target := by
    have h : Continuous fun y : V ↦ y + c := continuous_id.add continuous_const
    exact h.continuousAt (e.open_target.mem_nhds (hxc ▸ htarget))
  filter_upwards [h1, h2] with y hy hy'
  change e (quotient y) = y + c
  apply e.symm.injOn (e.map_source hy) hy'
  rw [e.left_inv hy]
  change quotient y = (torusChart p).symm (y + c)
  rw [torusChart_symm, quotient.map_add, hc, add_zero]

private theorem torus_transition (p q : Torus.{u}) {x : Torus.{u}}
    (hp : x ∈ (torusChart p).source) (hq : x ∈ (torusChart q).source) :
    (torusChart q ∘ (torusChart p).symm) =ᶠ[𝓝 (torusChart p x)]
      (fun y ↦ y + (torusChart q x - torusChart p x)) := by
  have hh := (torusChart p).left_inv hp
  rw [torusChart_symm] at hh
  rw [torusChart_symm]
  have hx : quotient (torusChart p x) ∈ (torusChart q).source := by rw [hh]; exact hq
  have h := torus_chart_affine q (torusChart p x) hx
  rwa [hh] at h

local instance torusManifold : IsManifold (𝓘(ℂ,V)) ω Torus.{u} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ u hu
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    range_id, inter_univ, OpenPartialHomeomorph.trans_source] at hu ⊢
  have hut : u ∈ (torusChart p).target := hu.1
  have huq : (torusChart p).symm u ∈ (torusChart q).source := hu.2
  have hp := (torusChart p).map_target hut
  have h := torus_transition p q hp huq
  rw [(torusChart p).right_inv hut] at h
  have ha : ContDiffAt ℂ ω (fun y : V ↦ y +
      (torusChart q ((torusChart p).symm u) - u)) u := by fun_prop
  exact (ha.congr_of_eventuallyEq h).contDiffWithinAt

private abbrev ProductManifold : Type u := V × Torus.{u}

local instance productCharted : ChartedSpace W ProductManifold.{u} := prodChartedSpace V V V Torus.{u}

private theorem product_chart (p : ProductManifold.{u}) :
    chartAt W p = (OpenPartialHomeomorph.refl V).prod (torusChart p.2) := rfl

private theorem product_chart_apply (p x : ProductManifold.{u}) :
    chartAt W p x = (x.1, torusChart p.2 x.2) := rfl

private theorem product_chart_symm (p : ProductManifold.{u}) (u : W) :
    (chartAt W p).symm u = (u.1, quotient u.2) := by
  change (u.1, (torusChart p.2).symm u.2) = _
  rw [torusChart_symm]

private theorem product_transition {p q x : ProductManifold.{u}}
    (hp : x ∈ (chartAt W p).source) (hq : x ∈ (chartAt W q).source) :
    (chartAt W q ∘ (chartAt W p).symm) =ᶠ[𝓝 (chartAt W p x)]
      (fun y ↦ y + (0, torusChart q.2 x.2 - torusChart p.2 x.2)) := by
  have hp' : x.2 ∈ (torusChart p.2).source := hp.2
  have hq' : x.2 ∈ (torusChart q.2).source := hq.2
  have he := torus_transition p.2 q.2 hp' hq'
  have h : Tendsto (Prod.snd : W → V) (𝓝 (chartAt W p x))
      (𝓝 (torusChart p.2 x.2)) := continuous_snd.continuousAt
  filter_upwards [h.eventually he] with y hy
  change (y.1, torusChart q.2 ((torusChart p.2).symm y.2)) = _
  exact Prod.ext (add_zero _).symm hy

private theorem product_transition_fderiv {p q x : ProductManifold.{u}}
    (hp : x ∈ (chartAt W p).source) (hq : x ∈ (chartAt W q).source) :
    fderiv ℝ (chartAt W q ∘ (chartAt W p).symm) (chartAt W p x) =
      ContinuousLinearMap.id ℝ W := by
  rw [(product_transition hp hq).fderiv_eq]
  exact ((hasFDerivAt_id _).add_const _).fderiv

private theorem torus_transition_fderiv {p q x : Torus.{u}}
    (hp : x ∈ (chartAt V p).source) (hq : x ∈ (chartAt V q).source) :
    fderiv ℝ (chartAt V q ∘ (chartAt V p).symm) (chartAt V p x) =
      ContinuousLinearMap.id ℝ V := by
  exact (torus_transition p q hp hq).fderiv_eq.trans ((hasFDerivAt_id _).add_const _).fderiv

private def constantForm {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {k : ℕ} (A : E [⋀^Fin k]→L[ℝ] ℝ)
    (h : ∀ {p q x : X}, x ∈ (chartAt E p).source → x ∈ (chartAt E q).source →
      fderiv ℝ (chartAt E q ∘ (chartAt E p).symm) (chartAt E p x) =
        ContinuousLinearMap.id ℝ E) : SmoothForm E X k where
  inChart _ _ := A
  smooth _ := contDiffOn_const
  compatible p q x hp hq := by
    rw [h hp hq]
    ext v
    rfl

private theorem ext_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (A : E [⋀^Fin k]→L[ℝ] ℝ) (u : E) :
    extDeriv (fun _ : E ↦ A) u = 0 := by
  rw [extDeriv, fderiv_const_apply]
  exact (alternatizeUncurryFinCLM (n := k) ℝ E ℝ).map_zero

private theorem constant_closed {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (A : SmoothForm E X 2)
    (h : ∀ p u, A.inChart p u = A.inChart p 0) : IsClosed A := by
  intro p u _
  have he : A.inChart p = fun _ ↦ A.inChart p 0 := funext (h p)
  rw [he, ext_const]

private def oneCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E →L[ℝ] ℝ) : E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  let e := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp (a.smulRight b)

private def wedgeCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E →L[ℝ] ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  alternatizeUncurryFin (oneCoeff a b)

private theorem wedge_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E →L[ℝ] ℝ) (u v : E) :
    wedgeCoeff a b ![u,v] = a u * b v - a v * b u := by
  have hex : extDeriv (oneCoeff a b) (0 : E) = wedgeCoeff a b := by
    simp [extDeriv, wedgeCoeff]
  rw [← hex, ext_one_apply (oneCoeff a b).differentiableAt]
  have h (w : E) : (fun x ↦ oneCoeff a b x (![w])) = ⇑(a.smulRight (b w)) := rfl
  simp [h]

private theorem pair_vector {E : Type*} (v : Fin 2 → E) : ![v 0, v 1] = v := by
  funext i
  fin_cases i <;> rfl

private theorem comp_pair {E F : Type*} (g : E → F) (a b : E) :
    g ∘ ![a,b] = ![g a,g b] := by
  funext i
  fin_cases i <;> rfl

private def reV : V →L[ℝ] ℝ :=
  Complex.reCLM.comp realLine.toContinuousLinearMap

private def imV : V →L[ℝ] ℝ :=
  Complex.imCLM.comp realLine.toContinuousLinearMap

private theorem reV_apply (v : V) : reV v = (v 0).re := rfl

private theorem imV_apply (v : V) : imV v = (v 0).im := rfl

private theorem reV_J (v : V) : reV (complexStructure v) = -imV v := by
  simp [reV_apply, imV_apply, structure_apply, smul_eq_mul, Complex.mul_re]

private theorem imV_J (v : V) : imV (complexStructure v) = reV v := by
  simp [reV_apply, imV_apply, structure_apply, smul_eq_mul, Complex.mul_im]

private theorem kahler : HasKahlerFormWithExactRicci (n := 1) (Y := Torus.{u}) := by
  let a : SmoothForm V Torus.{u} 2 := constantForm (wedgeCoeff reV imV) torus_transition_fderiv
  refine ⟨a, ?_, constant_closed a (fun _ _ ↦ rfl), ?_,
    constantForm 0 torus_transition_fderiv, ?_⟩
  · intro p u hu v
    change wedgeCoeff reV imV (complexStructure ∘ v) = wedgeCoeff reV imV v
    rw [← pair_vector v, comp_pair]
    rw [wedge_eval, wedge_eval, reV_J, reV_J, imV_J, imV_J]
    ring
  · intro p u hu v hv
    change 0 < wedgeCoeff reV imV ![v, complexStructure v]
    rw [wedge_eval, imV_J, reV_J, reV_apply, imV_apply]
    have hn : v 0 ≠ 0 := by
      intro h
      apply hv
      funext i
      fin_cases i
      exact h
    have hsq : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 := by
      simpa only [Complex.normSq_apply, pow_two] using Complex.normSq_pos.mpr hn
    nlinarith
  · intro p u hu
    change extDeriv (fun _ : V ↦ (0 : V [⋀^Fin 1]→L[ℝ] ℝ)) u =
      iDelDelBar (fun _ : V ↦ Real.log (hermitianMatrix a p 0).det.re) u
    unfold iDelDelBar
    simp only [fderiv_const_apply, ContinuousLinearMap.zero_comp, ext_const, smul_zero]

private def baseRe : W →L[ℝ] ℝ := reV.comp (ContinuousLinearMap.fst ℝ V V)
private def baseIm : W →L[ℝ] ℝ := imV.comp (ContinuousLinearMap.fst ℝ V V)
private def fiberRe : W →L[ℝ] ℝ := reV.comp (ContinuousLinearMap.snd ℝ V V)
private def fiberIm : W →L[ℝ] ℝ := imV.comp (ContinuousLinearMap.snd ℝ V V)

private def mixed : W [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeCoeff baseRe fiberRe + wedgeCoeff baseIm fiberIm

private theorem mixed_eval (u v : W) :
    mixed ![u,v] =
      reV u.1 * reV v.2 - reV v.1 * reV u.2 +
      (imV u.1 * imV v.2 - imV v.1 * imV u.2) := by
  simp [mixed, wedge_eval, baseRe, baseIm, fiberRe, fiberIm]

private theorem J_prod (w : W) :
    complexStructure w = (complexStructure w.1, complexStructure w.2) := rfl

private def eta : SmoothForm W ProductManifold.{u} 2 :=
  constantForm (-mixed) (fun hp hq ↦ product_transition_fderiv hp hq)

private def omega : SmoothForm W ProductManifold.{u} 2 :=
  constantForm 0 (fun hp hq ↦ product_transition_fderiv hp hq)

private theorem eta_oneone : IsTypeOneOne eta := by
  intro p u hu v
  change (-mixed : W [⋀^Fin 2]→L[ℝ] ℝ) (complexStructure ∘ v) =
    (-mixed : W [⋀^Fin 2]→L[ℝ] ℝ) v
  rw [← pair_vector v, comp_pair]
  simp only [ContinuousAlternatingMap.neg_apply, mixed_eval, J_prod, reV_J, imV_J]
  ring

private def primitiveCoeff : W →L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ) :=
  oneCoeff baseRe fiberRe + oneCoeff baseIm fiberIm

private def primitiveForm : SmoothForm W ProductManifold.{u} 1 where
  inChart _ := primitiveCoeff
  smooth _ := primitiveCoeff.contDiff.contDiffOn
  compatible p q x hp hq := by
    rw [product_transition_fderiv hp hq]
    have hx : primitiveCoeff (chartAt W p x) = primitiveCoeff (chartAt W q x) := by
      change primitiveCoeff (x.1, torusChart p.2 x.2) =
        primitiveCoeff (x.1, torusChart q.2 x.2)
      ext v
      rfl
    rw [hx]
    ext v
    rfl

private theorem forms_cohomologous : SameDeRhamClass omega eta := by
  refine ⟨constant_closed omega (fun _ _ ↦ rfl), constant_closed eta (fun _ _ ↦ rfl),
    primitiveForm, ?_⟩
  intro p u hu
  change (0 : W [⋀^Fin 2]→L[ℝ] ℝ) - -mixed = extDeriv primitiveCoeff u
  rw [zero_sub, neg_neg, extDeriv, primitiveCoeff.fderiv]
  simp [primitiveCoeff, mixed, wedgeCoeff, alternatizeUncurryFin_add]

private theorem slice_fderiv (z : V) (p : Torus.{u}) (u : V)
    (hu : u ∈ (chartAt V p).target) :
    fderiv ℝ (chartAt W (z, (chartAt V p).symm u) ∘
      (fun y : Torus.{u} ↦ (z,y)) ∘ (chartAt V p).symm) u =
        ContinuousLinearMap.inr ℝ V V := by
  let x := (chartAt V p).symm u
  have hx : x ∈ (torusChart x).source := torusChart_mem x
  have hp : x ∈ (torusChart p).source := (torusChart p).map_target hu
  have h := torus_transition p x hp hx
  have hpu : torusChart p x = u := (torusChart p).right_inv hu
  rw [hpu] at h
  have he : (chartAt W (z, x) ∘ (fun y : Torus.{u} ↦ (z,y)) ∘ (chartAt V p).symm) =ᶠ[𝓝 u] (fun v : V ↦ (z, v + (torusChart x x - u))) := by
    filter_upwards [h] with v hv
    exact Prod.ext rfl hv
  change fderiv ℝ (chartAt W (z, x) ∘
      (fun y : Torus.{u} ↦ (z,y)) ∘ (chartAt V p).symm) u = _
  rw [he.fderiv_eq]
  let A := ContinuousLinearMap.inr ℝ V V
  have hA : (fun v : V ↦ A v + (z, torusChart x x - u)) =
      (fun v : V ↦ (z, v + (torusChart x x - u))) := by
    funext v
    exact Prod.ext (zero_add _) rfl
  rw [← hA]
  exact (A.hasFDerivAt.add_const (z, torusChart x x - u)).fderiv

private theorem slice_agreement (z : V) (p : Torus.{u}) (u : V)
    (hu : u ∈ (chartAt V p).target) :
    pullbackInChart eta (fun y : Torus.{u} ↦ (z,y)) p u =
      pullbackInChart omega (fun y : Torus.{u} ↦ (z,y)) p u := by
  unfold pullbackInChart
  simp only [slice_fderiv z p u hu]
  change (-mixed).compContinuousLinearMap (ContinuousLinearMap.inr ℝ V V) =
    (0 : W [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap (ContinuousLinearMap.inr ℝ V V)
  ext v
  rw [← pair_vector v]
  simp only [compContinuousLinearMap_apply, comp_pair, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  change -(mixed ![(0, v 0), (0, v 1)]) = 0
  simp [mixed_eval]


private theorem pullback_omega (T : ProductManifold.{u} → ProductManifold.{u})
    (p : ProductManifold.{u}) (u : W) : pullbackInChart omega T p u = 0 := by
  unfold pullbackInChart
  ext v
  rfl

private def horizontal : W := (line 1, 0)

private theorem mixed_nonzero_eval : mixed ![horizontal, vertical 1] = 1 := by
  have h1 : reV (line 1) = 1 := rfl
  have h2 : imV (line 1) = 0 := rfl
  change mixed ![(line 1, 0), (0, line 1)] = 1
  simp [mixed_eval, h1, h2]

private theorem no_pullback_eq (T : ProductManifold.{u} → ProductManifold.{u}) :
    ¬ PullbackEq omega eta T := by
  intro h
  let p : ProductManifold.{u} := (0, 0)
  have he := h p (chartAt W p p) ((chartAt W p).map_source (mem_chart_source W p))
  rw [pullback_omega] at he
  change (0 : W [⋀^Fin 2]→L[ℝ] ℝ) = -mixed at he
  have hv := congrArg (fun A : W [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![horizontal, vertical 1]) he
  norm_num [mixed_nonzero_eval] at hv

private theorem no_potential (φ : ProductManifold.{u} → ℝ)
    (hs : ∀ p, ContDiffOn ℝ ∞ (φ ∘ (chartAt W p).symm) (chartAt W p).target)
    (he : ∀ p u, u ∈ (chartAt W p).target → iDelDelBar (φ ∘ (chartAt W p).symm) u = mixed) :
    False := by
  let f : W → ℝ := fun x ↦ φ (x.1, quotient x.2)
  have hrep (p : ProductManifold.{u}) : φ ∘ (chartAt W p).symm = f := by
    funext x
    exact congrArg φ (product_chart_symm p x)
  have htwo : (2 : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hlift (x : W) : ContDiffAt ℝ ∞ f x ∧
      ∀ a b, iDelDelBar f x ![a,b] = mixed ![a,b] := by
    let p : ProductManifold.{u} := (x.1, quotient x.2)
    let c : W := (0, torusChart p.2 p.2 - x.2)
    have hmem : p ∈ (chartAt W p).source := mem_chart_source W p
    have hc : x + c = chartAt W p p := by
      rw [product_chart_apply]
      apply Prod.ext
      · change x.1 + 0 = x.1
        simp
      · change x.2 + (torusChart p.2 p.2 - x.2) = torusChart p.2 p.2
        abel
    have hq : quotient c.2 = 0 := by
      have h := (torusChart p.2).left_inv (torusChart_mem p.2)
      rw [torusChart_symm] at h
      change quotient (torusChart p.2 p.2 - x.2) = 0
      rw [quotient.map_sub, h]
      exact sub_self _
    have hperiod (y : W) : f (y + c) = f y := by
      change φ (y.1 + 0, quotient (y.2 + c.2)) = _
      simp [quotient.map_add, hq, f]
    have ht : x + c ∈ (chartAt W p).target := hc.symm ▸ (chartAt W p).map_source hmem
    have hsm := (hs p).contDiffAt ((chartAt W p).open_target.mem_nhds ht)
    have hdd := he p (x + c) ht
    rw [hrep] at hsm hdd
    have hp : (fun y : W ↦ f (y+c)) = f := funext hperiod
    constructor
    · have ht' : ContDiffAt ℝ ∞ (fun y : W ↦ y+c) x := by fun_prop
      have hh := hsm.comp x ht'
      change ContDiffAt ℝ ∞ (fun y ↦ f (y+c)) x at hh
      rwa [hp] at hh
    · intro a b
      have h := ddbar_affine (ContinuousLinearMap.id ℂ W) c (x := x) (f := f)
        (hsm.of_le htwo) a b
      change iDelDelBar (fun y ↦ f (y+c)) x ![a,b] =
          iDelDelBar f (x+c) ![a,b] at h
      rw [hp, hdd] at h
      exact h
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun x ↦ (hlift x).1
  have hb (z : V) : Bornology.IsBounded (range (fun w : ℂ ↦ f (z,line w))) := by
    have hq := quotient_local.isOpenMap.isQuotientMap quotient_continuous quotient_surjective
    have hz : Continuous (fun y : Torus.{u} ↦ φ (z,y)) := by
      apply hq.continuous_iff.mpr
      change Continuous (fun w : V ↦ f (z,w))
      fun_prop
    apply (isCompact_range hz).isBounded.subset
    rintro _ ⟨w, rfl⟩
    exact ⟨quotient (line w), rfl⟩
  have hz (x : W) : iDelDelBar f x ![vertical 1, vertical Complex.I] = 0 := by
    rw [(hlift x).2]
    change mixed ![(0, line 1), (0, line Complex.I)] = 0
    simp [mixed_eval]
  have hconst := bounded_vertical_constant f hf hb hz
  let g : V → ℝ := fun z ↦ f (z,0)
  have hg : ContDiff ℝ ∞ g := by dsimp [g]; fun_prop
  let A := ContinuousLinearMap.fst ℂ V V
  have hfg : (fun y : W ↦ g (A y + 0)) = f := by
    funext x
    change g (x.1 + 0) = f x
    rw [add_zero]
    exact hconst x.1 0 x.2
  have h := ddbar_affine A 0 (x := (0 : W)) (f := g)
    ((hg.of_le htwo).contDiffAt) horizontal (vertical 1)
  change iDelDelBar (fun y : W ↦ g (A y + 0)) 0 ![horizontal, vertical 1] =
      iDelDelBar g (A 0 + 0) ![line 1, 0] at h
  rw [hfg, (hlift 0).2, mixed_nonzero_eval] at h
  have hzero : iDelDelBar g (A 0 + 0) ![line 1, 0] = 0 :=
    (iDelDelBar g (A 0 + 0)).map_coord_zero (i := 1) (by rfl)
  rw [hzero] at h
  exact one_ne_zero h

private theorem no_pullback_potential (T : ProductManifold.{u} → ProductManifold.{u}) :
    ¬ PullbackCohomologous omega eta T := by
  rintro ⟨φ, hs, he⟩
  refine no_potential φ hs (fun p u hu ↦ ?_)
  have h := he p u hu
  rw [pullback_omega] at h
  change (0 : W [⋀^Fin 2]→L[ℝ] ℝ) - -mixed =
    iDelDelBar (φ ∘ (chartAt W p).symm) u at h
  simpa only [zero_sub, neg_neg] using h.symm

end

end Mo334732

open Mo334732 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334732.main) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro h
  obtain ⟨T, _, _, ht⟩ := @h 1 1 Torus inferInstance inferInstance
    Homeomorph.ulift.secondCountableTopology inferInstance torusCharted torusManifold
    kahler eta omega eta_oneone (fun _ _ _ _ ↦ rfl) slice_agreement forms_cohomologous
  exact ht.elim (no_pullback_eq T) (no_pullback_potential T)
