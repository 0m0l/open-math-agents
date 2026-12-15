import OMAStatements.S_mo_372257

open Bundle Set Filter OMA.S_mo_372257
open scoped Manifold ContDiff Topology

lemma oma_chart {𝕜 V B M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [TopologicalSpace M] [ChartedSpace V M] (f : M → B) (x : M) :
    MDifferentiableAt 𝓘(𝕜, V) 𝓘(𝕜, B) f x ↔
      ContinuousAt f x ∧ DifferentiableAt 𝕜 (f ∘ (chartAt V x).symm) (chartAt V x x) := by
  rw [mdifferentiableAt_iff]
  simp [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, differentiableWithinAt_univ]

lemma oma_mfderiv {𝕜 V B M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [TopologicalSpace M] [ChartedSpace V M] {f : M → B} {x : M}
    (h : MDifferentiableAt 𝓘(𝕜, V) 𝓘(𝕜, B) f x) (X : V) :
    (mfderiv 𝓘(𝕜, V) 𝓘(𝕜, B) f x (show TangentSpace 𝓘(𝕜, V) x from X) : B) =
      fderiv 𝕜 (f ∘ (chartAt V x).symm) (chartAt V x x) X := by
  have hh := congrArg (fun (L : TangentSpace 𝓘(𝕜, V) x →L[𝕜] TangentSpace 𝓘(𝕜, B) (f x)) =>
    (L (show TangentSpace 𝓘(𝕜, V) x from X) : B)) h.mfderiv
  simp [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq] at hh
  exact hh

lemma oma_congr {V M B : Type*} [NormedAddCommGroup V]
    [TopologicalSpace M] [ChartedSpace V M] {f g : M → B} {x : M}
    (h : f =ᶠ[𝓝 x] g) : f ∘ (chartAt V x).symm =ᶠ[𝓝 (chartAt V x x)] g ∘ (chartAt V x).symm := by
  have hx := mem_chart_source V x
  have hcont := ((chartAt V x).symm.continuousAt ((chartAt V x).map_source hx)).tendsto
  rw [(chartAt V x).left_inv hx] at hcont
  exact h.comp_tendsto hcont

lemma oma_split {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W]
    [IsScalarTower ℝ ℂ W] (a : ℂ) (Y : W) : a • Y = a.re • Y + a.im • (Complex.I • Y) := by
  conv_lhs => rw [← Complex.re_add_im a]
  rw [add_smul, ← smul_smul]
  simp only [← Complex.coe_algebraMap, algebraMap_smul]

section
variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
  [IsScalarTower ℝ ℂ B]

lemma oma_cr [IsScalarTower ℝ ℂ V] {f : V → B} {z : V} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔
      ∀ X, fderiv ℝ f z (Complex.I • X) = Complex.I • fderiv ℝ f z X := by
  rw [differentiableAt_iff_restrictScalars ℝ hf]
  constructor
  · rintro ⟨L, hL⟩ X
    rw [← hL]
    exact L.map_smul _ _
  · intro h
    let L := fderiv ℝ f z
    change ∀ X, L (Complex.I • X) = Complex.I • L X at h
    have hex (a : ℂ) (X : V) : L (a • X) = a • L X := by
      rw [oma_split a X, map_add, map_smul, map_smul, h, ← oma_split]
    let K : V →L[ℂ] B :=
      { toFun := L
        map_add' := L.map_add
        map_smul' := hex
        cont := L.continuous }
    exact ⟨K, by ext X; rfl⟩

lemma oma_alg (L K : V →L[ℝ] B) (X : V) :
    (L + Complex.I • K) (Complex.I • X) = Complex.I • (L + Complex.I • K) X ↔
      K X + Complex.I • K (Complex.I • X) = Complex.I • (L X + Complex.I • L (Complex.I • X)) := by
  simp only [add_apply, smul_apply, smul_add, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  constructor <;> intro h
  · rw [← add_neg_eq_iff_eq_add] at h
    rw [← h]
    abel
  · rw [← add_neg_eq_iff_eq_add] at h
    simp only [neg_neg] at h
    calc
      _ = (K X + Complex.I • K (Complex.I • X) + L (Complex.I • X)) + -K X := by abel
      _ = _ := by rw [h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] {E : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace B E)] [FiberBundle B E] [VectorBundle ℂ B E]

lemma oma_bundle_cr [IsScalarTower ℝ ℂ V] (a b u : ∀ x, E x) (hu : ∀ x, u x = a x + Complex.I • b x)
    (ha : MDifferentiable 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, B)) (fun x => (⟨x, a x⟩ : TotalSpace B E)))
    (hb : MDifferentiable 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, B)) (fun x => (⟨x, b x⟩ : TotalSpace B E))) :
    MDifferentiable 𝓘(ℂ, V) (𝓘(ℂ, V).prod 𝓘(ℂ, B)) (fun x => (⟨x, u x⟩ : TotalSpace B E)) ↔
    ∀ (x : M) (X : TangentSpace 𝓘(ℝ, V) x),
      dolbeault (V := V) (B := B) b x X = Complex.I • dolbeault (V := V) (B := B) a x X := by
  change (∀ x, MDifferentiableAt _ _ _ x) ↔ _
  apply forall_congr'
  intro x
  let e := trivializationAt B E x
  let coord (p : ∀ y, E y) (y : M) := (e (TotalSpace.mk' B y (p y))).2
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt B E x
  have ha' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, B) (coord a) x := by
    exact (mdifferentiableAt_section 𝓘(ℝ, V) a).1 (ha x)
  have hb' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, B) (coord b) x := by
    exact (mdifferentiableAt_section 𝓘(ℝ, V) b).1 (hb x)
  have hag := (oma_chart (𝕜 := ℝ) (coord a) x).1 ha'
  have hbg := (oma_chart (𝕜 := ℝ) (coord b) x).1 hb'
  have huv : coord u =ᶠ[𝓝 x] (fun y => coord a y + Complex.I • coord b y) := by
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    simp only [coord, ← e.continuousLinearMapAt_apply_of_mem ℂ hy, hu y, map_add, map_smul]
  have huc : ContinuousAt (coord u) x :=
    (hag.1.add (hbg.1.const_smul Complex.I)).congr huv.symm
  have hug := (hag.2.hasFDerivAt.add (hbg.2.hasFDerivAt.const_smul Complex.I)).congr_of_eventuallyEq
    (oma_congr huv)
  rw [mdifferentiableAt_section 𝓘(ℂ, V) u]
  change MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, B) (coord u) x ↔ _
  rw [oma_chart, and_iff_right huc, oma_cr hug.differentiableAt, hug.fderiv]
  apply forall_congr'
  intro X
  rw [oma_alg]
  dsimp only [dolbeault]
  have hcoord (p : ∀ y, E y) (hp : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, B) (coord p) x) (Y : V) :
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B) (fun y => (trivializationAt B E x (TotalSpace.mk' B y (p y))).2) x Y : B) =
        fderiv ℝ (coord p ∘ (chartAt V x).symm) (chartAt V x x) Y := oma_mfderiv hp Y
  rw [hcoord a ha' X, hcoord b hb' X, hcoord a ha' (Complex.I • X), hcoord b hb' (Complex.I • X)]
  have hinj : Function.Injective (e.symmL ℂ x) := by
    intro v w hvw
    simpa only [e.continuousLinearMapAt_symmL he] using congrArg (e.continuousLinearMapAt ℂ x) hvw
  change _ ↔ e.symmL ℂ x _ = Complex.I • e.symmL ℂ x _
  rw [← (e.symmL ℂ x).map_smul, smul_comm Complex.I ((2 : ℂ)⁻¹), hinj.eq_iff,
    (smul_right_injective B (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))).eq_iff]
end

theorem OMA.solution : type_of% @OMA.S_mo_372257.main := by
  intro M V A B _ _ _ _ _ _ _ _ _ _ _ F E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c hc hi hr s hs hs₀
  have incl (q : ∀ x, F x) (hq : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, A)) ∞
      (fun x => (⟨x, q x⟩ : TotalSpace A F))) :
      MDifferentiable 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, B))
        (fun x => (⟨x, c x (q x, 0)⟩ : TotalSpace B E)) := by
    exact (hi.comp hq).mdifferentiable (by simp)
  have hc' (x : M) (a b : F x) : c x (a, b) = c x (a, 0) + Complex.I • c x (b, 0) := by
    rw [← hc x b 0, neg_zero, ← map_add]
    simp
  constructor
  · rintro ⟨v, t, hv, ht, hvt⟩
    exact ⟨t, ht, (oma_bundle_cr _ _ v (fun x => (hvt x).trans (hc' x (s x) (t x)))
      (incl s hs) (incl t ht)).1 hv⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨fun x => c x (s x, t x), t,
      (oma_bundle_cr _ _ _ (fun x => hc' x (s x) (t x)) (incl s hs) (incl t ht)).2 h,
      ht, fun _ => rfl⟩
