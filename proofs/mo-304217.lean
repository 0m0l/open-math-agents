import OMAStatements.S_mo_304217

open scoped ContDiff Manifold Topology

/-!
Disproof of MathOverflow 304217 (Is a Difference of Fiber Bundles a Fiber Bundle?):
We formalize S. carmeli's long-trefoil-escaping-to-infinity counterexample inside the trivial smooth
bundle `f : ℝ⁴ → ℝ¹` (`(t, x, y, z) ↦ t`).
- `Z ⊆ ℝ⁴` is the image of `Phi(t, u) = (t, (gamma (u - 1/t²)).1 + 1/t², ...)` for `t ≠ 0` and
  `(0, u, -1, 0)` for `t = 0`, where `gamma : ℝ → ℝ³` is a smooth long trefoil knot equal to
  `(s, -1, 0)` for `s ≤ 1` and `(s - 20, -1, 0)` for `s ≥ 25`.
- `Z` is a closed embedded smooth 2-submanifold of `ℝ⁴`, and `f|_Z : Z → ℝ¹` is a globally trivial
  smooth fiber bundle with fiber `ℝ`.
- Over `t = 0`, the complement fiber is `ℝ³ \ {y = -1, z = 0} ≃ₜ ℝ × ℝ × S¹`, whose fundamental
  group is abelian.
- Over any `t₁ ≠ 0`, the complement fiber is homeomorphic to `KCompl = ℝ³ \ range gamma`. We build
  an explicit 3-sheeted covering space of `KCompl` by gluing left, middle (braid-twisted), and
  right slabs and exhibit two loops with non-commuting `S₃` monodromies, showing `π₁(KCompl)` is
  non-abelian. Hence `f|_{ℝ⁴ \ Z}` cannot be locally trivial near `0`.
-/

namespace OMA.P_mo_304217

-- ============================================================================
-- 1. Abelian fundamental group of ℝ × (ℝ × AddCircle (2π)) and ℝ³ \ line
-- ============================================================================

noncomputable def homeomorphFundamentalGroup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (h x) where
  toFun := FundamentalGroup.map ⟨h, h.continuous⟩ x
  invFun := FundamentalGroup.mapOfEq ⟨h.symm, h.symm.continuous⟩ (h.symm_apply_apply x)
  left_inv γ := by
    rw [FundamentalGroup.mapOfEq_apply]
    refine Quotient.inductionOn γ fun p ↦ ?_
    change ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p) ⟨h, h.continuous⟩).map
      ⟨h.symm, h.symm.continuous⟩).cast _ _ = Path.Homotopic.Quotient.mk p
    rw [← Path.Homotopic.Quotient.map_comp]
    apply congr_arg Path.Homotopic.Quotient.mk
    ext t
    simp
  right_inv γ := by
    rw [FundamentalGroup.mapOfEq_apply]
    refine Quotient.inductionOn γ fun p ↦ ?_
    change ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p)
      ⟨h.symm, h.symm.continuous⟩).cast _ _).map ⟨h, h.continuous⟩ = Path.Homotopic.Quotient.mk p
    rw [Path.Homotopic.Quotient.map_cast, ← Path.Homotopic.Quotient.map_comp]
    apply congr_arg Path.Homotopic.Quotient.mk
    ext t
    simp
  map_mul' := (FundamentalGroup.map ⟨h, h.continuous⟩ x).map_mul'

lemma fundamentalGroup_comm_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (x : X) (hcomm : ∀ a b : FundamentalGroup Y (h x), a * b = b * a) :
    ∀ a b : FundamentalGroup X x, a * b = b * a := by
  intro a b
  let e := homeomorphFundamentalGroup h x
  apply e.injective
  rw [map_mul, map_mul]
  exact hcomm (e a) (e b)

lemma fundamentalGroup_comm_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y)
    (hX : ∀ a b : FundamentalGroup X x, a * b = b * a)
    (hY : ∀ a b : FundamentalGroup Y y, a * b = b * a) :
    ∀ a b : FundamentalGroup (X × Y) (x, y), a * b = b * a := by
  let f : FundamentalGroup (X × Y) (x, y) →* FundamentalGroup X x × FundamentalGroup Y y :=
    MonoidHom.prod (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (x, y))
      (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ (x, y))
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (x, y) a =
        FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (x, y) b := congr_arg Prod.fst hab
    have h2 : FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ (x, y) a =
        FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ (x, y) b := congr_arg Prod.snd hab
    obtain ⟨pa⟩ := a
    obtain ⟨pb⟩ := b
    have h1' : Path.Homotopic (pa.map continuous_fst) (pb.map continuous_fst) :=
      Quotient.exact h1
    have h2' : Path.Homotopic (pa.map continuous_snd) (pb.map continuous_snd) :=
      Quotient.exact h2
    obtain ⟨H1⟩ := h1'
    obtain ⟨H2⟩ := h2'
    apply Quotient.sound
    refine ⟨{
      toFun := fun p ↦ (H1 p, H2 p)
      continuous_toFun := H1.continuous.prodMk H2.continuous
      map_zero_left := fun t ↦ Prod.ext (H1.map_zero_left t) (H2.map_zero_left t)
      map_one_left := fun t ↦ Prod.ext (H1.map_one_left t) (H2.map_one_left t)
      prop' := fun t s hs ↦ Prod.ext (H1.prop' t s hs) (H2.prop' t s hs)
    }⟩
  intro a b
  apply hinj
  rw [map_mul, map_mul]
  exact Prod.ext (hX _ _) (hY _ _)

lemma fundamentalGroup_comm_real (x : ℝ) :
    ∀ a b : FundamentalGroup ℝ x, a * b = b * a := by
  intro a b
  exact Subsingleton.elim _ _

lemma fundamentalGroup_comm_addCircle (x : AddCircle (2 * Real.pi)) :
    ∀ a b : FundamentalGroup (AddCircle (2 * Real.pi)) x, a * b = b * a := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hcov := AddCircle.isAddQuotientCoveringMap_coe (2 * Real.pi)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective x
  let e : FundamentalGroup (AddCircle (2 * Real.pi)) x ≃*
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
    hcov.fundamentalGroupEquiv ⟨r, hr⟩
  intro a b
  apply e.injective
  rw [map_mul, map_mul]
  exact mul_comm (e a) (e b)

/-- Homeomorphism between `ℝ × (ℝ × ℝ)` minus the line `{y = -1, z = 0}`
and `ℝ × (ℝ × AddCircle (2 * π))`. -/
noncomputable def lineComplementHomeomorph :
    {p : ℝ × ℝ × ℝ // ¬ (p.2.1 = -1 ∧ p.2.2 = 0)} ≃ₜ ℝ × ℝ × AddCircle (2 * Real.pi) := by
  let e1 : {p : ℝ × ℝ × ℝ // ¬ (p.2.1 = -1 ∧ p.2.2 = 0)} ≃ₜ ℝ × {w : ℂ // w ≠ 0} :=
    { toFun := fun ⟨⟨x, y, z⟩, h⟩ ↦
        (x, ⟨Complex.equivRealProdCLM.symm (y + 1, z), by
          intro h0
          apply h
          have hre := congr_arg Complex.re h0
          have him := congr_arg Complex.im h0
          simp at hre him
          exact ⟨by linarith, him⟩⟩)
      invFun := fun ⟨x, ⟨w, hw⟩⟩ ↦
        ⟨(x, w.re - 1, w.im), by
          rintro ⟨h1, h2⟩
          dsimp at h1 h2
          apply hw
          apply Complex.ext
          · simp; linarith
          · simp [h2]⟩
      left_inv := fun ⟨⟨x, y, z⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, ⟨w, _⟩⟩ ↦ by
        refine Prod.ext rfl (Subtype.ext ?_)
        apply Complex.ext <;> simp
      continuous_toFun := by
        refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val) (Continuous.subtype_mk ?_ _)
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).add continuous_const).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_fst.prodMk
          (((Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const).prodMk
            (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd))) }
  let e2 : {w : ℂ // w ≠ 0} ≃ₜ ℝ × Circle :=
    { toFun := fun ⟨w, hw⟩ ↦
        (Real.log ‖w‖, ⟨w / (‖w‖ : ℂ), by
          show w / (‖w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]⟩)
      invFun := fun ⟨s, u⟩ ↦
        ⟨(Real.exp s : ℂ) * u.1, mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero s))
          (Circle.coe_ne_zero u)⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        ext
        simp [Real.exp_log (norm_pos_iff.mpr hw),
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]
      right_inv := fun ⟨s, u⟩ ↦ by
        have hu : ‖(u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
        ext
        · simp [hu, Real.log_exp]
        · simp [hu, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
      continuous_toFun := by
        refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
        · exact (continuous_norm.comp continuous_subtype_val).log
            (fun w ↦ norm_ne_zero_iff.mpr w.2)
        · exact continuous_subtype_val.div
            (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
            (fun w ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.2))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd) }
  exact e1.trans ((Homeomorph.refl ℝ).prodCongr
    (e2.trans ((Homeomorph.refl ℝ).prodCongr AddCircle.homeomorphCircle'.symm)))

lemma fundamentalGroup_comm_lineComplement
    (p : {p : ℝ × ℝ × ℝ // ¬ (p.2.1 = -1 ∧ p.2.2 = 0)}) :
    ∀ a b : FundamentalGroup {p : ℝ × ℝ × ℝ // ¬ (p.2.1 = -1 ∧ p.2.2 = 0)} p, a * b = b * a := by
  refine fundamentalGroup_comm_of_homeomorph lineComplementHomeomorph p ?_
  refine fundamentalGroup_comm_prod _ _ (fundamentalGroup_comm_real _) ?_
  exact fundamentalGroup_comm_prod _ _ (fundamentalGroup_comm_real _) (fundamentalGroup_comm_addCircle _)

-- ============================================================================
-- 2. Generic CocycleData: 3-sheeted covering space from locally constant S₃ cocycle
-- ============================================================================

structure CocycleData (Y : Type) [TopologicalSpace Y] (ι : Type) where
  U : ι → Set Y
  isOpen_U : ∀ i, IsOpen (U i)
  cover : ∀ y : Y, ∃ i, y ∈ U i
  g : ι → ι → Y → Equiv.Perm (Fin 3)
  locConst : ∀ i j y, y ∈ U i → y ∈ U j →
    ∃ W, IsOpen W ∧ y ∈ W ∧ ∀ y' ∈ W, y' ∈ U i → y' ∈ U j → g i j y' = g i j y
  g_self : ∀ i y, y ∈ U i → g i i y = 1
  g_comp : ∀ i j k y, y ∈ U i → y ∈ U j → y ∈ U k → g i j y * g j k y = g i k y

namespace CocycleData

variable {Y : Type} [TopologicalSpace Y] {ι : Type} (D : CocycleData Y ι)

abbrev Raw := Σ i : ι, {y : Y // y ∈ D.U i} × Fin 3

def rel (a b : D.Raw) : Prop :=
  a.2.1.1 = b.2.1.1 ∧ b.2.2 = D.g b.1 a.1 a.2.1.1 a.2.2

lemma rel_refl (a : D.Raw) : D.rel a a :=
  ⟨rfl, by rw [D.g_self a.1 a.2.1.1 a.2.1.2]; rfl⟩

lemma rel_symm {a b : D.Raw} (h : D.rel a b) : D.rel b a := by
  refine ⟨h.1.symm, ?_⟩
  rw [h.2, ← h.1]
  have hc := D.g_comp a.1 b.1 a.1 a.2.1.1 a.2.1.2 (h.1 ▸ b.2.1.2) a.2.1.2
  rw [D.g_self a.1 a.2.1.1 a.2.1.2] at hc
  change a.2.2 = (D.g a.1 b.1 a.2.1.1 * D.g b.1 a.1 a.2.1.1) a.2.2
  rw [hc]; rfl

lemma rel_trans {a b c : D.Raw} (hab : D.rel a b) (hbc : D.rel b c) : D.rel a c := by
  refine ⟨hab.1.trans hbc.1, ?_⟩
  rw [hbc.2, hab.2, ← hab.1]
  have hc := D.g_comp c.1 b.1 a.1 a.2.1.1 ((hab.1.trans hbc.1) ▸ c.2.1.2) (hab.1 ▸ b.2.1.2) a.2.1.2
  change (D.g c.1 b.1 a.2.1.1 * D.g b.1 a.1 a.2.1.1) a.2.2 = D.g c.1 a.1 a.2.1.1 a.2.2
  rw [hc]

def setoid : Setoid D.Raw :=
  ⟨D.rel, ⟨D.rel_refl, D.rel_symm, D.rel_trans⟩⟩

abbrev Total := Quotient D.setoid

def mkPt (i : ι) (y : {y : Y // y ∈ D.U i}) (c : Fin 3) : D.Total :=
  @Quotient.mk D.Raw D.setoid ⟨i, y, c⟩

def proj : D.Total → Y :=
  Quotient.lift (fun a ↦ a.2.1.1) (fun _ _ h ↦ h.1)

@[simp] lemma proj_mkPt (i : ι) (y : {y : Y // y ∈ D.U i}) (c : Fin 3) :
    D.proj (D.mkPt i y c) = y.1 := rfl

lemma continuous_proj : Continuous D.proj :=
  continuous_quot_lift _ (continuous_sigma fun _ ↦ continuous_subtype_val.comp continuous_fst)

lemma continuous_mkPt (i : ι) :
    Continuous (fun yc : {y : Y // y ∈ D.U i} × Fin 3 ↦ D.mkPt i yc.1 yc.2) :=
  continuous_quot_mk.comp (@continuous_sigmaMk ι (fun k ↦ {y : Y // y ∈ D.U k} × Fin 3) _ i)

lemma mkPt_injective (i : ι) :
    Function.Injective (fun yc : {y : Y // y ∈ D.U i} × Fin 3 ↦ D.mkPt i yc.1 yc.2) := by
  rintro ⟨y₁, c₁⟩ ⟨y₂, c₂⟩ h
  have hrel : D.rel ⟨i, y₁, c₁⟩ ⟨i, y₂, c₂⟩ := Quotient.exact h
  have hy : y₁ = y₂ := Subtype.ext hrel.1
  subst hy
  have hc : c₂ = c₁ := by
    simpa [D.g_self i y₁.1 y₁.2] using hrel.2
  exact Prod.ext rfl hc.symm

lemma isOpenMap_mkPt (i : ι) :
    IsOpenMap (fun yc : {y : Y // y ∈ D.U i} × Fin 3 ↦ D.mkPt i yc.1 yc.2) := by
  intro V hV
  rw [isOpen_coinduced, isOpen_sigma_iff]
  intro j
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨y, hyj⟩, c⟩ hmem
  rcases hmem with ⟨⟨⟨y', hy'i⟩, c'⟩, hV', heq⟩
  have hrel : D.rel ⟨i, ⟨y', hy'i⟩, c'⟩ ⟨j, ⟨y, hyj⟩, c⟩ := Quotient.exact heq
  have hyy' : y' = y := hrel.1
  subst y'
  have hc' : c' = D.g i j y c := (D.rel_symm hrel).2
  obtain ⟨W, hW_open, hyW, hW_eq⟩ := D.locConst i j y hy'i hyj
  have hV_slice : IsOpen {z : {y : Y // y ∈ D.U i} | (z, c') ∈ V} :=
    hV.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hV_slice
  have hyO : y ∈ O := by
    have : (⟨y, hy'i⟩ : {y : Y // y ∈ D.U i}) ∈ Subtype.val ⁻¹' O := by
      rw [hO_eq]; exact hV'
    exact this
  let S : Set ({y : Y // y ∈ D.U j} × Fin 3) :=
    (Subtype.val ⁻¹' (W ∩ D.U i ∩ O)) ×ˢ {c}
  have hS_open : IsOpen S :=
    (((hW_open.inter (D.isOpen_U i)).inter hO_open).preimage continuous_subtype_val).prod
      (isOpen_discrete _)
  have hS_mem : (⟨y, hyj⟩, c) ∈ S := ⟨⟨⟨hyW, hy'i⟩, hyO⟩, rfl⟩
  refine Filter.mem_of_superset (hS_open.mem_nhds hS_mem) ?_
  rintro ⟨⟨z, hzj⟩, c''⟩ ⟨⟨⟨hzW, hzi⟩, hzO⟩, hc''⟩
  have hc''eq : c'' = c := hc''
  subst c''
  refine ⟨(⟨z, hzi⟩, c'), ?_, ?_⟩
  · have : (⟨z, hzi⟩ : {y : Y // y ∈ D.U i}) ∈ Subtype.val ⁻¹' O := hzO
    rw [hO_eq] at this
    exact this
  · apply Quotient.sound
    refine ⟨rfl, ?_⟩
    have hgj := hW_eq z hzW hzi hzj
    have hcomp := D.g_comp j i j z hzj hzi hzj
    rw [D.g_self j z hzj] at hcomp
    rw [hc', ← hgj]
    change c = (D.g j i z * D.g i j z) c
    rw [hcomp]; rfl

noncomputable def trivInv (i : ι) : {y : Y // y ∈ D.U i} × Fin 3 ≃ₜ D.proj ⁻¹' D.U i :=
  have hbij : Function.Bijective
      (fun yc : {y : Y // y ∈ D.U i} × Fin 3 ↦ (⟨D.mkPt i yc.1 yc.2, yc.1.2⟩ : D.proj ⁻¹' D.U i)) := by
    refine ⟨fun _ _ h ↦ D.mkPt_injective i (congr_arg Subtype.val h), fun ⟨e, he⟩ ↦ ?_⟩
    obtain ⟨⟨j, y, c⟩, rfl⟩ := Quotient.exists_rep e
    have hyi : y.1 ∈ D.U i := he
    refine ⟨(⟨y.1, hyi⟩, D.g i j y.1 c), Subtype.ext ?_⟩
    apply Quotient.sound
    refine ⟨rfl, ?_⟩
    have hc := D.g_comp j i j y.1 y.2 hyi y.2
    rw [D.g_self j y.1 y.2] at hc
    change c = (D.g j i y.1 * D.g i j y.1) c
    rw [hc]; rfl
  let eqv := Equiv.ofBijective _ hbij
  { toEquiv := eqv
    continuous_toFun := Continuous.subtype_mk (D.continuous_mkPt i) _
    continuous_invFun := by
      rw [continuous_def]
      intro V hV
      have hopen : IsOpen ((fun yc : {y : Y // y ∈ D.U i} × Fin 3 ↦ D.mkPt i yc.1 yc.2) '' V) :=
        D.isOpenMap_mkPt i V hV
      have hpre : eqv.invFun ⁻¹' V =
          Subtype.val ⁻¹' ((fun yc : {y : Y // y ∈ D.U i} × Fin 3 ↦ D.mkPt i yc.1 yc.2) '' V) := by
        ext ⟨e, he⟩
        constructor
        · intro hmem
          refine ⟨eqv.symm ⟨e, he⟩, hmem, ?_⟩
          exact congr_arg Subtype.val (eqv.apply_symm_apply ⟨e, he⟩)
        · rintro ⟨yc, hycV, heq⟩
          have h1 : (⟨e, he⟩ : D.proj ⁻¹' D.U i) = eqv yc := Subtype.ext heq.symm
          change eqv.symm ⟨e, he⟩ ∈ V
          rw [h1, eqv.symm_apply_apply]
          exact hycV
      rw [hpre]
      exact hopen.preimage continuous_subtype_val }

noncomputable def triv (i : ι) : D.proj ⁻¹' D.U i ≃ₜ {y : Y // y ∈ D.U i} × Fin 3 :=
  (D.trivInv i).symm

lemma isCoveringMap : IsCoveringMap D.proj := by
  intro y
  obtain ⟨i, hyi⟩ := D.cover y
  have heven : IsEvenlyCovered D.proj y (Fin 3) :=
    ⟨inferInstance, D.U i, hyi, D.isOpen_U i, (D.isOpen_U i).preimage D.continuous_proj,
      D.triv i, fun x ↦ by
        have h := (D.trivInv i).apply_symm_apply x
        have hval := congr_arg Subtype.val h
        change ((D.triv i x).1 : Y) = D.proj x.1
        rw [← hval]; rfl⟩
  exact heven.to_isEvenlyCovered_preimage

end CocycleData

-- ============================================================================
-- 3. Generic GlueData: glue two covering spaces over an open cover U₁ ∪ U₂ = univ
-- ============================================================================

structure GlueData (Y E₁ E₂ : Type) [TopologicalSpace Y] [TopologicalSpace E₁] [TopologicalSpace E₂] where
  U₁ : Set Y
  U₂ : Set Y
  isOpen_U₁ : IsOpen U₁
  isOpen_U₂ : IsOpen U₂
  cover : ∀ y : Y, y ∈ U₁ ∨ y ∈ U₂
  p₁ : E₁ → U₁
  p₂ : E₂ → U₂
  cov₁ : IsCoveringMap p₁
  cov₂ : IsCoveringMap p₂
  ψ : {e : E₁ // (p₁ e).1 ∈ U₂} ≃ₜ {e : E₂ // (p₂ e).1 ∈ U₁}
  ψ_proj : ∀ e, (p₂ (ψ e).1).1 = (p₁ e.1).1

namespace GlueData

variable {Y E₁ E₂ : Type} [TopologicalSpace Y] [TopologicalSpace E₁] [TopologicalSpace E₂]
  (G : GlueData Y E₁ E₂)

def rel : E₁ ⊕ E₂ → E₁ ⊕ E₂ → Prop
  | Sum.inl a, Sum.inl b => a = b
  | Sum.inr a, Sum.inr b => a = b
  | Sum.inl a, Sum.inr b => ∃ h : (G.p₁ a).1 ∈ G.U₂, (G.ψ ⟨a, h⟩).1 = b
  | Sum.inr a, Sum.inl b => ∃ h : (G.p₁ b).1 ∈ G.U₂, (G.ψ ⟨b, h⟩).1 = a

lemma rel_refl : ∀ x : E₁ ⊕ E₂, G.rel x x
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

lemma rel_symm : ∀ {x y : E₁ ⊕ E₂}, G.rel x y → G.rel y x
  | Sum.inl _, Sum.inl _, h => h.symm
  | Sum.inr _, Sum.inr _, h => h.symm
  | Sum.inl _, Sum.inr _, h => h
  | Sum.inr _, Sum.inl _, h => h

lemma rel_trans : ∀ {x y z : E₁ ⊕ E₂}, G.rel x y → G.rel y z → G.rel x z
  | Sum.inl _, Sum.inl _, Sum.inl _, h1, h2 => h1.trans h2
  | Sum.inl _, Sum.inl _, Sum.inr _, h1, h2 => h1 ▸ h2
  | Sum.inl _, Sum.inr _, Sum.inl _, ⟨h1, e1⟩, ⟨h2, e2⟩ => by
      have hsub : G.ψ ⟨_, h1⟩ = G.ψ ⟨_, h2⟩ := Subtype.ext (e1.trans e2.symm)
      exact congr_arg Subtype.val (G.ψ.injective hsub)
  | Sum.inl _, Sum.inr _, Sum.inr _, h1, h2 => h2 ▸ h1
  | Sum.inr _, Sum.inl _, Sum.inl _, h1, h2 => h2 ▸ h1
  | Sum.inr _, Sum.inl _, Sum.inr _, ⟨h1, e1⟩, ⟨h2, e2⟩ => by
      have : h1 = h2 := rfl
      exact e1.symm.trans e2
  | Sum.inr _, Sum.inr _, Sum.inl _, h1, h2 => h1 ▸ h2
  | Sum.inr _, Sum.inr _, Sum.inr _, h1, h2 => h1.trans h2

def setoid : Setoid (E₁ ⊕ E₂) :=
  ⟨G.rel, ⟨G.rel_refl, G.rel_symm, G.rel_trans⟩⟩

abbrev Total := Quotient G.setoid

def inl (e : E₁) : G.Total := @Quotient.mk _ G.setoid (Sum.inl e)
def inr (e : E₂) : G.Total := @Quotient.mk _ G.setoid (Sum.inr e)

def proj : G.Total → Y :=
  Quotient.lift (Sum.elim (fun e ↦ (G.p₁ e).1) (fun e ↦ (G.p₂ e).1)) <| by
    rintro (a | a) (b | b) h
    · exact congr_arg (fun e ↦ (G.p₁ e).1) h
    · rcases h with ⟨h, rfl⟩; exact (G.ψ_proj ⟨a, h⟩).symm
    · rcases h with ⟨h, rfl⟩; exact G.ψ_proj ⟨b, h⟩
    · exact congr_arg (fun e ↦ (G.p₂ e).1) h

@[simp] lemma proj_inl (e : E₁) : G.proj (G.inl e) = (G.p₁ e).1 := rfl
@[simp] lemma proj_inr (e : E₂) : G.proj (G.inr e) = (G.p₂ e).1 := rfl

lemma continuous_proj : Continuous G.proj :=
  continuous_quot_lift _ (Continuous.sumElim (continuous_subtype_val.comp G.cov₁.continuous)
    (continuous_subtype_val.comp G.cov₂.continuous))

lemma continuous_inl : Continuous G.inl := continuous_quot_mk.comp _root_.continuous_inl
lemma continuous_inr : Continuous G.inr := continuous_quot_mk.comp _root_.continuous_inr

lemma inl_injective : Function.Injective G.inl := fun _ _ h ↦ Quotient.exact h
lemma inr_injective : Function.Injective G.inr := fun _ _ h ↦ Quotient.exact h

lemma isOpenMap_inl : IsOpenMap G.inl := by
  intro V hV
  rw [isOpen_coinduced, isOpen_sum_iff]
  constructor
  · convert hV using 1
    ext e
    exact ⟨fun ⟨e', he', heq⟩ ↦ (G.inl_injective heq) ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩
  · have hopen_sub : IsOpen {e₂ : E₂ | (G.p₂ e₂).1 ∈ G.U₁} :=
      G.isOpen_U₁.preimage (continuous_subtype_val.comp G.cov₂.continuous)
    have hV' : IsOpen ((G.ψ.symm) ⁻¹' {e₁ : {e : E₁ // (G.p₁ e).1 ∈ G.U₂} | e₁.1 ∈ V}) :=
      (hV.preimage continuous_subtype_val).preimage G.ψ.symm.continuous
    have himg : IsOpen (Subtype.val '' ((G.ψ.symm) ⁻¹' {e₁ : {e : E₁ // (G.p₁ e).1 ∈ G.U₂} | e₁.1 ∈ V})) :=
      hopen_sub.isOpenMap_subtype_val _ hV'
    convert himg using 1
    ext e₂
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e₁, he₁V, heq⟩
      obtain ⟨h2, hψ⟩ := Quotient.exact heq
      have h1 : (G.p₂ e₂).1 ∈ G.U₁ := by
        rw [← hψ, G.ψ_proj ⟨e₁, h2⟩]; exact (G.p₁ e₁).2
      refine ⟨⟨e₂, h1⟩, ?_, rfl⟩
      have : G.ψ.symm ⟨e₂, h1⟩ = ⟨e₁, h2⟩ := by
        apply G.ψ.injective
        rw [G.ψ.apply_symm_apply]
        exact Subtype.ext hψ.symm
      rw [this]; exact he₁V
    · rintro ⟨⟨e₂', h1⟩, heV, rfl⟩
      refine ⟨(G.ψ.symm ⟨e₂', h1⟩).1, heV, ?_⟩
      apply Quotient.sound
      exact ⟨(G.ψ.symm ⟨e₂', h1⟩).2, by simp⟩

lemma isOpenMap_inr : IsOpenMap G.inr := by
  intro V hV
  rw [isOpen_coinduced, isOpen_sum_iff]
  constructor
  · have hopen_sub : IsOpen {e₁ : E₁ | (G.p₁ e₁).1 ∈ G.U₂} :=
      G.isOpen_U₂.preimage (continuous_subtype_val.comp G.cov₁.continuous)
    have hV' : IsOpen (G.ψ ⁻¹' {e₂ : {e : E₂ // (G.p₂ e).1 ∈ G.U₁} | e₂.1 ∈ V}) :=
      (hV.preimage continuous_subtype_val).preimage G.ψ.continuous
    have himg : IsOpen (Subtype.val '' (G.ψ ⁻¹' {e₂ : {e : E₂ // (G.p₂ e).1 ∈ G.U₁} | e₂.1 ∈ V})) :=
      hopen_sub.isOpenMap_subtype_val _ hV'
    convert himg using 1
    ext e₁
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e₂, he₂V, heq⟩
      obtain ⟨h2, hψ⟩ := Quotient.exact heq
      refine ⟨⟨e₁, h2⟩, ?_, rfl⟩
      rw [hψ]; exact he₂V
    · rintro ⟨⟨e₁', h2⟩, heV, rfl⟩
      refine ⟨(G.ψ ⟨e₁', h2⟩).1, heV, ?_⟩
      apply Quotient.sound
      exact ⟨h2, rfl⟩
  · convert hV using 1
    ext e
    exact ⟨fun ⟨e', he', heq⟩ ↦ (G.inr_injective heq) ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩

noncomputable def homeomorph₁ : E₁ ≃ₜ G.proj ⁻¹' G.U₁ :=
  have hbij : Function.Bijective (fun e : E₁ ↦ (⟨G.inl e, (G.p₁ e).2⟩ : G.proj ⁻¹' G.U₁)) := by
    refine ⟨fun _ _ h ↦ G.inl_injective (congr_arg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨(e₁ | e₂), rfl⟩ := Quotient.exists_rep x
    · exact ⟨e₁, rfl⟩
    · refine ⟨(G.ψ.symm ⟨e₂, hx⟩).1, Subtype.ext ?_⟩
      apply Quotient.sound
      exact ⟨(G.ψ.symm ⟨e₂, hx⟩).2, by simp⟩
  let eqv := Equiv.ofBijective _ hbij
  { toEquiv := eqv
    continuous_toFun := Continuous.subtype_mk G.continuous_inl _
    continuous_invFun := by
      rw [continuous_def]
      intro V hV
      have hopen : IsOpen (G.inl '' V) := G.isOpenMap_inl V hV
      have hpre : eqv.invFun ⁻¹' V = Subtype.val ⁻¹' (G.inl '' V) := by
        ext ⟨x, hx⟩
        constructor
        · intro hmem
          refine ⟨eqv.symm ⟨x, hx⟩, hmem, ?_⟩
          exact congr_arg Subtype.val (eqv.apply_symm_apply ⟨x, hx⟩)
        · rintro ⟨e, heV, heq⟩
          have h1 : (⟨x, hx⟩ : G.proj ⁻¹' G.U₁) = eqv e := Subtype.ext heq.symm
          change eqv.symm ⟨x, hx⟩ ∈ V
          rw [h1, eqv.symm_apply_apply]
          exact heV
      rw [hpre]
      exact hopen.preimage continuous_subtype_val }

noncomputable def homeomorph₂ : E₂ ≃ₜ G.proj ⁻¹' G.U₂ :=
  have hbij : Function.Bijective (fun e : E₂ ↦ (⟨G.inr e, (G.p₂ e).2⟩ : G.proj ⁻¹' G.U₂)) := by
    refine ⟨fun _ _ h ↦ G.inr_injective (congr_arg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨(e₁ | e₂), rfl⟩ := Quotient.exists_rep x
    · refine ⟨(G.ψ ⟨e₁, hx⟩).1, Subtype.ext ?_⟩
      apply Quotient.sound
      exact ⟨hx, rfl⟩
    · exact ⟨e₂, rfl⟩
  let eqv := Equiv.ofBijective _ hbij
  { toEquiv := eqv
    continuous_toFun := Continuous.subtype_mk G.continuous_inr _
    continuous_invFun := by
      rw [continuous_def]
      intro V hV
      have hopen : IsOpen (G.inr '' V) := G.isOpenMap_inr V hV
      have hpre : eqv.invFun ⁻¹' V = Subtype.val ⁻¹' (G.inr '' V) := by
        ext ⟨x, hx⟩
        constructor
        · intro hmem
          refine ⟨eqv.symm ⟨x, hx⟩, hmem, ?_⟩
          exact congr_arg Subtype.val (eqv.apply_symm_apply ⟨x, hx⟩)
        · rintro ⟨e, heV, heq⟩
          have h1 : (⟨x, hx⟩ : G.proj ⁻¹' G.U₂) = eqv e := Subtype.ext heq.symm
          change eqv.symm ⟨x, hx⟩ ∈ V
          rw [h1, eqv.symm_apply_apply]
          exact heV
      rw [hpre]
      exact hopen.preimage continuous_subtype_val }

lemma isCoveringMap : IsCoveringMap G.proj := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  intro y _
  rcases G.cover y with hy1 | hy2
  · have h1 : IsCoveringMapOn G.proj G.U₁ :=
      IsCoveringMapOn.of_isCoveringMap_restrictPreimage (f := G.proj) (s := G.U₁) G.isOpen_U₁
        (G.isOpen_U₁.preimage G.continuous_proj) <| by
        have hfun : G.U₁.restrictPreimage G.proj = G.p₁ ∘ G.homeomorph₁.symm := by
          ext x
          change G.proj x.1 = (G.p₁ (G.homeomorph₁.symm x)).1
          have h := congr_arg Subtype.val (G.homeomorph₁.apply_symm_apply x)
          rw [← h]; rfl
        rw [hfun]
        exact G.cov₁.comp_homeomorph G.homeomorph₁.symm
    exact h1 y hy1
  · have h2 : IsCoveringMapOn G.proj G.U₂ :=
      IsCoveringMapOn.of_isCoveringMap_restrictPreimage (f := G.proj) (s := G.U₂) G.isOpen_U₂
        (G.isOpen_U₂.preimage G.continuous_proj) <| by
        have hfun : G.U₂.restrictPreimage G.proj = G.p₂ ∘ G.homeomorph₂.symm := by
          ext x
          change G.proj x.1 = (G.p₂ (G.homeomorph₂.symm x)).1
          have h := congr_arg Subtype.val (G.homeomorph₂.apply_symm_apply x)
          rw [← h]; rfl
        rw [hfun]
        exact G.cov₂.comp_homeomorph G.homeomorph₂.symm
    exact h2 y hy2

end GlueData

-- ============================================================================
-- 0. EuclideanSpace coordinate equivalences
-- ============================================================================

noncomputable def e1 : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

noncomputable def e2 : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let lin : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  lin.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

noncomputable def e3 : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let lin : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun v ↦ (v 0, v 1, v 2)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  lin.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm

noncomputable def e4 : (ℝ × ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let lin : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun v ↦ (v 0, v 1, v 2, v 3)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  lin.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 4) ℝ).symm

noncomputable def e22 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 4) :=
  let lin : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
    { toFun := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ (a, b, c, d)
      invFun := fun ⟨a, b, c, d⟩ ↦ ((a, b), (c, d))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  ((e2.symm.prodCongr e2.symm).trans lin.toContinuousLinearEquiv).trans e4

@[simp] lemma e4_symm_e4 (p : ℝ × ℝ × ℝ × ℝ) : e4.symm (e4 p) = p := e4.symm_apply_apply p
@[simp] lemma e4_e4_symm (v : EuclideanSpace ℝ (Fin 4)) : e4 (e4.symm v) = v := e4.apply_symm_apply v
@[simp] lemma e2_symm_e2 (p : ℝ × ℝ) : e2.symm (e2 p) = p := e2.symm_apply_apply p
@[simp] lemma e2_e2_symm (v : EuclideanSpace ℝ (Fin 2)) : e2 (e2.symm v) = v := e2.apply_symm_apply v

lemma e22_mk_zero (t u : ℝ) : e22 (e2 (t, u), 0) = e4 (t, u, 0, 0) := by
  have h0 : e2.symm (0 : EuclideanSpace ℝ (Fin 2)) = (0, 0) := map_zero e2.symm
  change e4 ((e2.symm (e2 (t, u))).1, (e2.symm (e2 (t, u))).2, (e2.symm 0).1, (e2.symm 0).2) = _
  rw [e2_symm_e2, h0]

-- ============================================================================
-- 1. Smooth building blocks: theta, rampH, uX, uY, gamma
-- ============================================================================

noncomputable def theta (x : ℝ) : ℝ :=
  3 * Real.pi * Real.smoothTransition ((x - 1) / 4)

lemma contDiff_theta : ContDiff ℝ ∞ theta := by
  unfold theta
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const 4))

lemma theta_of_le_one {x : ℝ} (hx : x ≤ 1) : theta x = 0 := by
  unfold theta
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma theta_of_five_le {x : ℝ} (hx : 5 ≤ x) : theta x = 3 * Real.pi := by
  unfold theta
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma cos_three_pi : Real.cos (3 * Real.pi) = -1 := by
  have : (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi := by ring
  rw [this, Real.cos_add_two_pi, Real.cos_pi]

lemma sin_three_pi : Real.sin (3 * Real.pi) = 0 := by
  have : (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi := by ring
  rw [this, Real.sin_add_two_pi, Real.sin_pi]

noncomputable def rampH (u : ℝ) : ℝ :=
  if u ≤ 2 then u * Real.smoothTransition u
  else 4 - (4 - u) * Real.smoothTransition (4 - u)

lemma rampH_eq_left {u : ℝ} (hu : u ≤ 3) : rampH u = u * Real.smoothTransition u := by
  unfold rampH
  split_ifs with h
  · rfl
  · have h1 : 1 ≤ u := by linarith
    have h2 : 1 ≤ 4 - u := by linarith
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
    ring

lemma rampH_eq_right {u : ℝ} (hu : 1 ≤ u) : rampH u = 4 - (4 - u) * Real.smoothTransition (4 - u) := by
  unfold rampH
  split_ifs with h
  · have h2 : 1 ≤ 4 - u := by linarith
    rw [Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.one_of_one_le h2]
    ring
  · rfl

lemma contDiff_rampH : ContDiff ℝ ∞ rampH := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge u 3 with hu | hu
  · have hfun : ContDiff ℝ ∞ (fun t : ℝ ↦ t * Real.smoothTransition t) :=
      contDiff_id.mul Real.smoothTransition.contDiff
    refine hfun.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hu] with t ht
    exact rampH_eq_left ht.le
  · have hfun : ContDiff ℝ ∞ (fun t : ℝ ↦ 4 - (4 - t) * Real.smoothTransition (4 - t)) :=
      contDiff_const.sub ((contDiff_const.sub contDiff_id).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))
    refine hfun.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (by linarith : (1 : ℝ) < u)] with t ht
    exact rampH_eq_right ht.le

lemma rampH_of_nonpos {u : ℝ} (hu : u ≤ 0) : rampH u = 0 := by
  rw [rampH_eq_left (by linarith), Real.smoothTransition.zero_of_nonpos hu, mul_zero]

lemma rampH_of_mem_Icc {u : ℝ} (h1 : 1 ≤ u) (h3 : u ≤ 3) : rampH u = u := by
  rw [rampH_eq_left h3, Real.smoothTransition.one_of_one_le h1, mul_one]

lemma rampH_of_four_le {u : ℝ} (hu : 4 ≤ u) : rampH u = 4 := by
  rw [rampH_eq_right (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

lemma strictMonoOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : StrictMonoOn f (Set.Icc a b)) (h2 : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hyb
  · exact h1 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hbx
    · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy.le, hy.2⟩ hxy
    · exact (h1 ⟨hx.1, hbx.le⟩ ⟨hx.1.trans hbx.le, le_rfl⟩ hbx).trans
        (h2 ⟨le_rfl, hyb.le.trans hy.2⟩ ⟨hyb.le, hy.2⟩ hyb)

lemma rampH_strictMonoOn : StrictMonoOn rampH (Set.Icc 0 4) := by
  have h1 : StrictMonoOn rampH (Set.Icc 0 1) := by
    intro a ha b hb hab
    rw [rampH_eq_left (by linarith [ha.2]), rampH_eq_left (by linarith [hb.2])]
    rcases ha.1.eq_or_lt with rfl | ha0
    · rw [zero_mul]
      exact mul_pos hab (Real.smoothTransition.pos_of_pos hab)
    · calc a * Real.smoothTransition a
          < b * Real.smoothTransition a := mul_lt_mul_of_pos_right hab (Real.smoothTransition.pos_of_pos ha0)
        _ ≤ b * Real.smoothTransition b :=
            mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hab.le) (by linarith)
  have h2 : StrictMonoOn rampH (Set.Icc 1 3) := by
    intro a ha b hb hab
    rw [rampH_of_mem_Icc ha.1 ha.2, rampH_of_mem_Icc hb.1 hb.2]
    exact hab
  have h3 : StrictMonoOn rampH (Set.Icc 3 4) := by
    intro a ha b hb hab
    rw [rampH_eq_right (by linarith [ha.1]), rampH_eq_right (by linarith [hb.1])]
    have hlt := h1 (a := 4 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
      (b := 4 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    rw [rampH_eq_left (by linarith [hb.1]), rampH_eq_left (by linarith [ha.1])] at hlt
    linarith
  exact strictMonoOn_Icc_union (strictMonoOn_Icc_union h1 h2) h3

noncomputable def uX (u : ℝ) : ℝ :=
  6 + u * (1 - Real.smoothTransition (u - 3 / 2)) + (4 - u) * Real.smoothTransition (u - 3 / 2)

noncomputable def uY (u : ℝ) : ℝ :=
  1 + rampH u / 2

lemma contDiff_uX : ContDiff ℝ ∞ uX := by
  unfold uX
  have hw : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.smoothTransition (u - 3 / 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (contDiff_const.add (contDiff_id.mul (contDiff_const.sub hw))).add
    ((contDiff_const.sub contDiff_id).mul hw)

lemma contDiff_uY : ContDiff ℝ ∞ uY :=
  contDiff_const.add (contDiff_rampH.div_const 2)

lemma uX_of_le {u : ℝ} (hu : u ≤ 3 / 2) : uX u = 6 + u := by
  unfold uX; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma uX_of_ge {u : ℝ} (hu : 5 / 2 ≤ u) : uX u = 10 - u := by
  unfold uX; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma six_le_uX {u : ℝ} (h0 : 0 ≤ u) (h4 : u ≤ 4) : 6 ≤ uX u := by
  unfold uX
  have hw0 := Real.smoothTransition.nonneg (u - 3 / 2)
  have hw1 := Real.smoothTransition.le_one (u - 3 / 2)
  nlinarith

lemma uX_le_ten {u : ℝ} (h0 : 0 ≤ u) (h4 : u ≤ 4) : uX u ≤ 10 := by
  unfold uX
  have hw0 := Real.smoothTransition.nonneg (u - 3 / 2)
  have hw1 := Real.smoothTransition.le_one (u - 3 / 2)
  nlinarith

lemma uY_of_nonpos {u : ℝ} (hu : u ≤ 0) : uY u = 1 := by
  unfold uY; rw [rampH_of_nonpos hu]; ring

lemma uY_of_mem_Icc {u : ℝ} (h1 : 1 ≤ u) (h3 : u ≤ 3) : uY u = 1 + u / 2 := by
  unfold uY; rw [rampH_of_mem_Icc h1 h3]

lemma uY_of_four_le {u : ℝ} (hu : 4 ≤ u) : uY u = 3 := by
  unfold uY; rw [rampH_of_four_le hu]; norm_num

lemma uY_strictMonoOn : StrictMonoOn uY (Set.Icc 0 4) := by
  intro a ha b hb hab
  unfold uY
  have := rampH_strictMonoOn ha hb hab
  linarith

lemma one_lt_uY {u : ℝ} (h0 : 0 < u) (h4 : u ≤ 4) : 1 < uY u := by
  rw [← uY_of_nonpos le_rfl]
  exact uY_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨h0.le, h4⟩ h0

lemma uY_lt_three {u : ℝ} (h0 : 0 ≤ u) (h4 : u < 4) : uY u < 3 := by
  rw [← uY_of_four_le le_rfl]
  exact uY_strictMonoOn ⟨h0, h4.le⟩ ⟨by norm_num, le_rfl⟩ h4

lemma one_le_uY {u : ℝ} (h0 : 0 ≤ u) (h4 : u ≤ 4) : 1 ≤ uY u := by
  rcases h0.eq_or_lt with rfl | h0'
  · rw [uY_of_nonpos le_rfl]
  · exact (one_lt_uY h0' h4).le

lemma uY_le_three {u : ℝ} (h0 : 0 ≤ u) (h4 : u ≤ 4) : uY u ≤ 3 := by
  rcases h4.eq_or_lt with rfl | h4'
  · rw [uY_of_four_le le_rfl]
  · exact (uY_lt_three h0 h4').le

noncomputable def gamma (s : ℝ) : ℝ × ℝ × ℝ :=
  if s ≤ 6 then (s, -Real.cos (theta s), -Real.sin (theta s))
  else if s ≤ 10 then (uX (s - 6), uY (s - 6), 0)
  else if s ≤ 16 then (16 - s, 3, 0)
  else if s ≤ 20 then (6 - uX (s - 16), 4 - uY (s - 16), 0)
  else (s - 20, Real.cos (theta (s - 20)), Real.sin (theta (s - 20)))

lemma gamma_eq_piece1 {s : ℝ} (hs : s ≤ 6) :
    gamma s = (s, -Real.cos (theta s), -Real.sin (theta s)) := by
  unfold gamma; rw [if_pos hs]

lemma gamma_eq_piece2 {s : ℝ} (h5 : 5 ≤ s) (h11 : s ≤ 11) :
    gamma s = (uX (s - 6), uY (s - 6), 0) := by
  unfold gamma
  split_ifs with h6 h10 h16 h20
  · rw [theta_of_five_le h5, cos_three_pi, sin_three_pi, uX_of_le (by linarith), uY_of_nonpos (by linarith)]
    refine Prod.ext (by ring) (Prod.ext (by norm_num) (by norm_num))
  · rfl
  · rw [uX_of_ge (by linarith), uY_of_four_le (by linarith)]
    refine Prod.ext (by ring) (Prod.ext rfl rfl)
  · linarith
  · linarith

lemma gamma_eq_piece3 {s : ℝ} (h10 : 10 ≤ s) (h16 : s ≤ 16) :
    gamma s = (16 - s, 3, 0) := by
  unfold gamma
  split_ifs with h6 h10'
  · linarith
  · have heq : s = 10 := by linarith
    subst heq
    rw [uX_of_ge (by norm_num), uY_of_four_le (by norm_num)]
    refine Prod.ext (by norm_num) (Prod.ext rfl rfl)
  · rfl

lemma gamma_eq_piece4 {s : ℝ} (h15 : 15 ≤ s) (h21 : s ≤ 21) :
    gamma s = (6 - uX (s - 16), 4 - uY (s - 16), 0) := by
  unfold gamma
  split_ifs with h6 h10 h16 h20
  · linarith
  · linarith
  · rw [uX_of_le (by linarith), uY_of_nonpos (by linarith)]
    refine Prod.ext (by ring) (Prod.ext (by norm_num) rfl)
  · rfl
  · rw [theta_of_le_one (by linarith), Real.cos_zero, Real.sin_zero,
      uX_of_ge (by linarith), uY_of_four_le (by linarith)]
    refine Prod.ext (by ring) (Prod.ext (by norm_num) rfl)

lemma gamma_eq_piece5 {s : ℝ} (h20 : 20 ≤ s) :
    gamma s = (s - 20, Real.cos (theta (s - 20)), Real.sin (theta (s - 20))) := by
  unfold gamma
  split_ifs with h6 h10 h16 h20'
  · linarith
  · linarith
  · linarith
  · have heq : s = 20 := by linarith
    subst heq
    rw [theta_of_le_one (by norm_num), Real.cos_zero, Real.sin_zero,
      uX_of_ge (by norm_num), uY_of_four_le (by norm_num)]
    refine Prod.ext (by norm_num) (Prod.ext (by norm_num) rfl)
  · rfl

lemma gamma_of_le_one {s : ℝ} (hs : s ≤ 1) : gamma s = (s, -1, 0) := by
  rw [gamma_eq_piece1 (by linarith), theta_of_le_one hs, Real.cos_zero, Real.sin_zero]
  simp

lemma gamma_of_ge_25 {s : ℝ} (hs : 25 ≤ s) : gamma s = (s - 20, -1, 0) := by
  rw [gamma_eq_piece5 (by linarith), theta_of_five_le (by linarith), cos_three_pi, sin_three_pi]

lemma contDiff_gamma : ContDiff ℝ ∞ gamma := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases h6 : s < 6
  · have hf : ContDiff ℝ ∞ (fun t : ℝ ↦ (t, -Real.cos (theta t), -Real.sin (theta t))) :=
      contDiff_id.prodMk ((Real.contDiff_cos.comp contDiff_theta).neg.prodMk
        (Real.contDiff_sin.comp contDiff_theta).neg)
    exact hf.contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem (gt_mem_nhds h6)
      fun t ht ↦ gamma_eq_piece1 ht.le)
  · by_cases h11 : s < 11
    · have hf : ContDiff ℝ ∞ (fun t : ℝ ↦ (uX (t - 6), uY (t - 6), (0 : ℝ))) :=
        (contDiff_uX.comp (contDiff_id.sub contDiff_const)).prodMk
          ((contDiff_uY.comp (contDiff_id.sub contDiff_const)).prodMk contDiff_const)
      refine hf.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith : (5 : ℝ) < s) h11] with t ht
      exact gamma_eq_piece2 ht.1.le ht.2.le
    · by_cases h16 : s < 16
      · have hf : ContDiff ℝ ∞ (fun t : ℝ ↦ (16 - t, (3 : ℝ), (0 : ℝ))) :=
          (contDiff_const.sub contDiff_id).prodMk (contDiff_const.prodMk contDiff_const)
        refine hf.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds (by linarith : (10 : ℝ) < s) h16] with t ht
        exact gamma_eq_piece3 ht.1.le ht.2.le
      · by_cases h21 : s < 21
        · have hf : ContDiff ℝ ∞ (fun t : ℝ ↦ (6 - uX (t - 16), 4 - uY (t - 16), (0 : ℝ))) :=
            (contDiff_const.sub (contDiff_uX.comp (contDiff_id.sub contDiff_const))).prodMk
              ((contDiff_const.sub (contDiff_uY.comp (contDiff_id.sub contDiff_const))).prodMk contDiff_const)
          refine hf.contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds (by linarith : (15 : ℝ) < s) h21] with t ht
          exact gamma_eq_piece4 ht.1.le ht.2.le
        · have hf : ContDiff ℝ ∞ (fun t : ℝ ↦ (t - 20, Real.cos (theta (t - 20)), Real.sin (theta (t - 20)))) :=
            (contDiff_id.sub contDiff_const).prodMk
              ((Real.contDiff_cos.comp (contDiff_theta.comp (contDiff_id.sub contDiff_const))).prodMk
                (Real.contDiff_sin.comp (contDiff_theta.comp (contDiff_id.sub contDiff_const))))
          refine hf.contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds (by linarith : (20 : ℝ) < s)] with t ht
          exact gamma_eq_piece5 ht.le

-- Injectivity of gamma
lemma gamma_injective : Function.Injective gamma := by
  suffices ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → gamma s₁ = gamma s₂ → s₁ = s₂ by
    intro a b h
    rcases le_total a b with hab | hba
    · exact this a b hab h
    · exact (this b a hba h.symm).symm
  intro s₁ s₂ hle heq
  have hx := congr_arg Prod.fst heq
  have hy := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) heq
  have hz := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq
  -- Classify s₁ and s₂ into the 5 half-open pieces: (-∞, 6], (6, 10], (10, 16], (16, 20], (20, ∞)
  by_cases h1 : s₁ ≤ 6
  · rw [gamma_eq_piece1 h1] at hx hy hz
    have hy1 : (gamma s₁).2.1 ≤ 1 := by
      rw [gamma_eq_piece1 h1]; dsimp; linarith [Real.neg_one_le_cos (theta s₁)]
    by_cases h2 : s₂ ≤ 6
    · rw [gamma_eq_piece1 h2] at hx; exact hx
    · by_cases h2' : s₂ ≤ 10
      · rw [gamma_eq_piece2 (by linarith) (by linarith)] at hy
        dsimp at hy
        have := one_lt_uY (u := s₂ - 6) (by linarith) (by linarith)
        linarith [Real.neg_one_le_cos (theta s₁)]
      · by_cases h2'' : s₂ ≤ 16
        · rw [gamma_eq_piece3 (by linarith) h2''] at hy
          dsimp at hy; linarith [Real.neg_one_le_cos (theta s₁)]
        · by_cases h2''' : s₂ ≤ 20
          · rw [gamma_eq_piece4 (by linarith) (by linarith)] at hx hy
            dsimp at hx hy
            rcases h2'''.eq_or_lt with rfl | h2lt
            · rw [uX_of_ge (by norm_num)] at hx
              rw [uY_of_four_le (by norm_num)] at hy
              have hs1 : s₁ = 0 := by linarith
              subst hs1
              rw [theta_of_le_one (by norm_num), Real.cos_zero] at hy
              linarith
            · have := uY_lt_three (u := s₂ - 16) (by linarith) (by linarith)
              linarith [Real.neg_one_le_cos (theta s₁)]
          · rw [gamma_eq_piece5 (by linarith)] at hx hy hz
            dsimp at hx hy hz
            have hth : theta s₁ = theta (s₂ - 20) := congr_arg theta hx
            rw [hth] at hy hz
            have hc0 : Real.cos (theta (s₂ - 20)) = 0 := by linarith
            have hs0 : Real.sin (theta (s₂ - 20)) = 0 := by linarith
            have hsq := Real.sin_sq_add_cos_sq (theta (s₂ - 20))
            nlinarith
  · by_cases h1' : s₁ ≤ 10
    · rw [gamma_eq_piece2 (by linarith) (by linarith)] at hx hy
      dsimp at hx hy
      by_cases h2' : s₂ ≤ 10
      · rw [gamma_eq_piece2 (by linarith) (by linarith)] at hy
        dsimp at hy
        have hinj : s₁ - 6 = s₂ - 6 :=
          uY_strictMonoOn.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hy
        linarith
      · by_cases h2'' : s₂ ≤ 16
        · rw [gamma_eq_piece3 (by linarith) h2''] at hx hy
          dsimp at hx hy
          have h10 : s₁ = 10 := by
            by_contra hne
            have hlt : s₁ < 10 := lt_of_le_of_ne h1' hne
            have := uY_lt_three (u := s₁ - 6) (by linarith) (by linarith)
            linarith
          subst h10
          rw [uX_of_ge (by norm_num)] at hx
          linarith
        · by_cases h2''' : s₂ ≤ 20
          · rw [gamma_eq_piece4 (by linarith) (by linarith)] at hx
            dsimp at hx
            have h6a := six_le_uX (u := s₁ - 6) (by linarith) (by linarith)
            have h6b := six_le_uX (u := s₂ - 16) (by linarith) (by linarith)
            linarith
          · rw [gamma_eq_piece5 (by linarith)] at hy
            dsimp at hy
            have := one_lt_uY (u := s₁ - 6) (by linarith) (by linarith)
            linarith [Real.cos_le_one (theta (s₂ - 20))]
    · by_cases h1'' : s₁ ≤ 16
      · rw [gamma_eq_piece3 (by linarith) h1''] at hx hy
        dsimp at hx hy
        by_cases h2'' : s₂ ≤ 16
        · rw [gamma_eq_piece3 (by linarith) h2''] at hx
          dsimp at hx; linarith
        · by_cases h2''' : s₂ ≤ 20
          · rw [gamma_eq_piece4 (by linarith) (by linarith)] at hy
            dsimp at hy
            have := one_lt_uY (u := s₂ - 16) (by linarith) (by linarith)
            linarith
          · rw [gamma_eq_piece5 (by linarith)] at hy
            dsimp at hy
            linarith [Real.cos_le_one (theta (s₂ - 20))]
      · by_cases h1''' : s₁ ≤ 20
        · rw [gamma_eq_piece4 (by linarith) (by linarith)] at hx hy
          dsimp at hx hy
          by_cases h2''' : s₂ ≤ 20
          · rw [gamma_eq_piece4 (by linarith) (by linarith)] at hy
            dsimp at hy
            have hy' : uY (s₁ - 16) = uY (s₂ - 16) := by linarith
            have hinj := uY_strictMonoOn.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hy'
            linarith
          · rw [gamma_eq_piece5 (by linarith)] at hx hy
            dsimp at hx hy
            have h6 := six_le_uX (u := s₁ - 16) (by linarith) (by linarith)
            linarith
        · rw [gamma_eq_piece5 (by linarith), gamma_eq_piece5 (by linarith)] at hx
          dsimp at hx; linarith

-- Boundedness of g(s) = gamma(s) - (s, -1, 0)
noncomputable def gShift (s : ℝ) : ℝ × ℝ × ℝ :=
  let p := gamma s
  (p.1 - s, p.2.1 + 1, p.2.2)

lemma contDiff_gShift : ContDiff ℝ ∞ gShift := by
  unfold gShift
  have hg := contDiff_gamma
  exact ((contDiff_fst.comp hg).sub contDiff_id).prodMk
    (((contDiff_fst.comp (contDiff_snd.comp hg)).add contDiff_const).prodMk
      (contDiff_snd.comp (contDiff_snd.comp hg)))

lemma gShift_of_le_one {s : ℝ} (hs : s ≤ 1) : gShift s = (0, 0, 0) := by
  unfold gShift
  rw [gamma_of_le_one hs]
  ext <;> norm_num

lemma gShift_fst_bound (s : ℝ) : |(gShift s).1| ≤ 30 := by
  unfold gShift
  by_cases h6 : s ≤ 6
  · rw [gamma_eq_piece1 h6]; dsimp; norm_num
  · by_cases h10 : s ≤ 10
    · rw [gamma_eq_piece2 (by linarith) (by linarith)]; dsimp
      have h1 := six_le_uX (u := s - 6) (by linarith) (by linarith)
      have h2 := uX_le_ten (u := s - 6) (by linarith) (by linarith)
      rw [abs_le]; constructor <;> linarith
    · by_cases h16 : s ≤ 16
      · rw [gamma_eq_piece3 (by linarith) h16]; dsimp
        rw [abs_le]; constructor <;> linarith
      · by_cases h20 : s ≤ 20
        · rw [gamma_eq_piece4 (by linarith) (by linarith)]; dsimp
          have h1 := six_le_uX (u := s - 16) (by linarith) (by linarith)
          have h2 := uX_le_ten (u := s - 16) (by linarith) (by linarith)
          rw [abs_le]; constructor <;> linarith
        · rw [gamma_eq_piece5 (by linarith)]; dsimp
          rw [abs_le]; constructor <;> linarith

-- ============================================================================
-- 2. Explicit global straightening diffeomorphisms of gamma on 8 open intervals
-- ============================================================================

structure StraightChart where
  I : Set ℝ
  isOpen_I : IsOpen I
  fwd : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  inv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  contDiff_fwd : ContDiff ℝ ∞ fwd
  contDiff_inv : ContDiff ℝ ∞ inv
  left_inv : ∀ p, inv (fwd p) = p
  right_inv : ∀ p, fwd (inv p) = p
  straight : ∀ s ∈ I, fwd (gamma s) = (s, 0, 0)

lemma exists_straightChart (s₀ : ℝ) : ∃ C : StraightChart, s₀ ∈ C.I := by
  by_cases h1 : s₀ < 6
  · refine ⟨{
      I := Set.Iio 6, isOpen_I := isOpen_Iio
      fwd := fun ⟨x, y, z⟩ ↦ (x, y + Real.cos (theta x), z + Real.sin (theta x))
      inv := fun ⟨a, b, c⟩ ↦ (a, b - Real.cos (theta a), c - Real.sin (theta a))
      contDiff_fwd := contDiff_fst.prodMk
        (((contDiff_fst.comp contDiff_snd).add (Real.contDiff_cos.comp (contDiff_theta.comp contDiff_fst))).prodMk
          ((contDiff_snd.comp contDiff_snd).add (Real.contDiff_sin.comp (contDiff_theta.comp contDiff_fst))))
      contDiff_inv := contDiff_fst.prodMk
        (((contDiff_fst.comp contDiff_snd).sub (Real.contDiff_cos.comp (contDiff_theta.comp contDiff_fst))).prodMk
          ((contDiff_snd.comp contDiff_snd).sub (Real.contDiff_sin.comp (contDiff_theta.comp contDiff_fst))))
      left_inv := fun ⟨x, y, z⟩ ↦ by refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
      right_inv := fun ⟨a, b, c⟩ ↦ by refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
      straight := fun s hs ↦ by
        rw [gamma_eq_piece1 (le_of_lt hs)]
        refine Prod.ext rfl (Prod.ext (by ring) (by ring)) }, h1⟩
  by_cases h2 : s₀ < 7.5
  · refine ⟨{
      I := Set.Ioo 5 7.5, isOpen_I := isOpen_Ioo
      fwd := fun ⟨x, y, z⟩ ↦ (x, y - uY (x - 6), z)
      inv := fun ⟨a, b, c⟩ ↦ (a, b + uY (a - 6), c)
      contDiff_fwd := contDiff_fst.prodMk
        (((contDiff_fst.comp contDiff_snd).sub (contDiff_uY.comp (contDiff_fst.sub contDiff_const))).prodMk
          (contDiff_snd.comp contDiff_snd))
      contDiff_inv := contDiff_fst.prodMk
        (((contDiff_fst.comp contDiff_snd).add (contDiff_uY.comp (contDiff_fst.sub contDiff_const))).prodMk
          (contDiff_snd.comp contDiff_snd))
      left_inv := fun ⟨x, y, z⟩ ↦ by refine Prod.ext rfl (Prod.ext (by ring) rfl)
      right_inv := fun ⟨a, b, c⟩ ↦ by refine Prod.ext rfl (Prod.ext (by ring) rfl)
      straight := fun s hs ↦ by
        rw [gamma_eq_piece2 hs.1.le (by linarith [hs.2]), uX_of_le (by linarith [hs.2])]
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : 6 + (s - 6) - 6 = s - 6 := by ring
        dsimp; rw [this]; ring }, ⟨by linarith, h2⟩⟩
  by_cases h3 : s₀ < 9
  · refine ⟨{
      I := Set.Ioo 7 9, isOpen_I := isOpen_Ioo
      fwd := fun ⟨x, y, z⟩ ↦ (6 + 2 * (y - 1), x - uX (2 * (y - 1)), z)
      inv := fun ⟨a, b, c⟩ ↦ (b + uX (a - 6), 1 + (a - 6) / 2, c)
      contDiff_fwd :=
        (contDiff_const.add (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const))).prodMk
          ((contDiff_fst.sub (contDiff_uX.comp (contDiff_const.mul
            ((contDiff_fst.comp contDiff_snd).sub contDiff_const)))).prodMk (contDiff_snd.comp contDiff_snd))
      contDiff_inv :=
        ((contDiff_fst.comp contDiff_snd).add (contDiff_uX.comp (contDiff_fst.sub contDiff_const))).prodMk
          ((contDiff_const.add ((contDiff_fst.sub contDiff_const).div_const 2)).prodMk (contDiff_snd.comp contDiff_snd))
      left_inv := fun ⟨x, y, z⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext (by ring) rfl)
        have : 6 + 2 * (y - 1) - 6 = 2 * (y - 1) := by ring
        dsimp; rw [this]; ring
      right_inv := fun ⟨a, b, c⟩ ↦ by
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : 2 * (1 + (a - 6) / 2 - 1) = a - 6 := by ring
        dsimp; rw [this]; ring
      straight := fun s hs ↦ by
        rw [gamma_eq_piece2 (by linarith [hs.1]) (by linarith [hs.2]),
          uY_of_mem_Icc (by linarith [hs.1]) (by linarith [hs.2])]
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : 2 * (1 + (s - 6) / 2 - 1) = s - 6 := by ring
        dsimp; rw [this]; ring }, ⟨by linarith, h3⟩⟩
  by_cases h4 : s₀ < 16
  · refine ⟨{
      I := Set.Ioo 8.5 16, isOpen_I := isOpen_Ioo
      fwd := fun ⟨x, y, z⟩ ↦ (16 - x, y - uY (10 - x), z)
      inv := fun ⟨a, b, c⟩ ↦ (16 - a, b + uY (a - 6), c)
      contDiff_fwd := (contDiff_const.sub contDiff_fst).prodMk
        (((contDiff_fst.comp contDiff_snd).sub (contDiff_uY.comp (contDiff_const.sub contDiff_fst))).prodMk
          (contDiff_snd.comp contDiff_snd))
      contDiff_inv := (contDiff_const.sub contDiff_fst).prodMk
        (((contDiff_fst.comp contDiff_snd).add (contDiff_uY.comp (contDiff_fst.sub contDiff_const))).prodMk
          (contDiff_snd.comp contDiff_snd))
      left_inv := fun ⟨x, y, z⟩ ↦ by
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : 16 - x - 6 = 10 - x := by ring
        dsimp; rw [this]; ring
      right_inv := fun ⟨a, b, c⟩ ↦ by
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : 10 - (16 - a) = a - 6 := by ring
        dsimp; rw [this]; ring
      straight := fun s hs ↦ by
        rcases le_or_gt s 11 with h11 | h11
        · rw [gamma_eq_piece2 (by linarith [hs.1]) h11, uX_of_ge (by linarith [hs.1])]
          refine Prod.ext (by ring) (Prod.ext ?_ rfl)
          have : 10 - (10 - (s - 6)) = s - 6 := by ring
          dsimp; rw [this]; ring
        · rw [gamma_eq_piece3 (by linarith) hs.2.le]
          refine Prod.ext (by ring) (Prod.ext ?_ rfl)
          have : 10 - (16 - s) = s - 6 := by ring
          dsimp; rw [this, uY_of_four_le (by linarith)]; ring }, ⟨by linarith, h4⟩⟩
  by_cases h5 : s₀ < 17.5
  · refine ⟨{
      I := Set.Ioo 15 17.5, isOpen_I := isOpen_Ioo
      fwd := fun ⟨x, y, z⟩ ↦ (16 - x, y - (4 - uY (-x)), z)
      inv := fun ⟨a, b, c⟩ ↦ (16 - a, b + (4 - uY (a - 16)), c)
      contDiff_fwd := (contDiff_const.sub contDiff_fst).prodMk
        (((contDiff_fst.comp contDiff_snd).sub
          (contDiff_const.sub (contDiff_uY.comp contDiff_fst.neg))).prodMk (contDiff_snd.comp contDiff_snd))
      contDiff_inv := (contDiff_const.sub contDiff_fst).prodMk
        (((contDiff_fst.comp contDiff_snd).add
          (contDiff_const.sub (contDiff_uY.comp (contDiff_fst.sub contDiff_const)))).prodMk (contDiff_snd.comp contDiff_snd))
      left_inv := fun ⟨x, y, z⟩ ↦ by
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : 16 - x - 16 = -x := by ring
        dsimp; rw [this]; ring
      right_inv := fun ⟨a, b, c⟩ ↦ by
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : -(16 - a) = a - 16 := by ring
        dsimp; rw [this]; ring
      straight := fun s hs ↦ by
        rw [gamma_eq_piece4 hs.1.le (by linarith [hs.2]), uX_of_le (by linarith [hs.2])]
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : -(6 - (6 + (s - 16))) = s - 16 := by ring
        dsimp; rw [this]; ring }, ⟨by linarith, h5⟩⟩
  by_cases h6 : s₀ < 19
  · refine ⟨{
      I := Set.Ioo 17 19, isOpen_I := isOpen_Ioo
      fwd := fun ⟨x, y, z⟩ ↦ (16 + 2 * (3 - y), x - (6 - uX (2 * (3 - y))), z)
      inv := fun ⟨a, b, c⟩ ↦ (b + (6 - uX (a - 16)), 3 - (a - 16) / 2, c)
      contDiff_fwd :=
        (contDiff_const.add (contDiff_const.mul (contDiff_const.sub (contDiff_fst.comp contDiff_snd)))).prodMk
          ((contDiff_fst.sub (contDiff_const.sub (contDiff_uX.comp
            (contDiff_const.mul (contDiff_const.sub (contDiff_fst.comp contDiff_snd)))))).prodMk
            (contDiff_snd.comp contDiff_snd))
      contDiff_inv :=
        ((contDiff_fst.comp contDiff_snd).add
          (contDiff_const.sub (contDiff_uX.comp (contDiff_fst.sub contDiff_const)))).prodMk
          ((contDiff_const.sub ((contDiff_fst.sub contDiff_const).div_const 2)).prodMk (contDiff_snd.comp contDiff_snd))
      left_inv := fun ⟨x, y, z⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext (by ring) rfl)
        have : 16 + 2 * (3 - y) - 16 = 2 * (3 - y) := by ring
        dsimp; rw [this]; ring
      right_inv := fun ⟨a, b, c⟩ ↦ by
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : 2 * (3 - (3 - (a - 16) / 2)) = a - 16 := by ring
        dsimp; rw [this]; ring
      straight := fun s hs ↦ by
        rw [gamma_eq_piece4 (by linarith [hs.1]) (by linarith [hs.2]),
          uY_of_mem_Icc (by linarith [hs.1]) (by linarith [hs.2])]
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : 2 * (3 - (4 - (1 + (s - 16) / 2))) = s - 16 := by ring
        dsimp; rw [this]; ring }, ⟨by linarith, h6⟩⟩
  by_cases h7 : s₀ < 21
  · refine ⟨{
      I := Set.Ioo 18.5 21, isOpen_I := isOpen_Ioo
      fwd := fun ⟨x, y, z⟩ ↦ (x + 20, y - (4 - uY (x + 4)), z)
      inv := fun ⟨a, b, c⟩ ↦ (a - 20, b + (4 - uY (a - 16)), c)
      contDiff_fwd := (contDiff_fst.add contDiff_const).prodMk
        (((contDiff_fst.comp contDiff_snd).sub
          (contDiff_const.sub (contDiff_uY.comp (contDiff_fst.add contDiff_const)))).prodMk
          (contDiff_snd.comp contDiff_snd))
      contDiff_inv := (contDiff_fst.sub contDiff_const).prodMk
        (((contDiff_fst.comp contDiff_snd).add
          (contDiff_const.sub (contDiff_uY.comp (contDiff_fst.sub contDiff_const)))).prodMk
          (contDiff_snd.comp contDiff_snd))
      left_inv := fun ⟨x, y, z⟩ ↦ by
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : x + 20 - 16 = x + 4 := by ring
        dsimp; rw [this]; ring
      right_inv := fun ⟨a, b, c⟩ ↦ by
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : a - 20 + 4 = a - 16 := by ring
        dsimp; rw [this]; ring
      straight := fun s hs ↦ by
        rw [gamma_eq_piece4 (by linarith [hs.1]) hs.2.le, uX_of_ge (by linarith [hs.1])]
        refine Prod.ext (by ring) (Prod.ext ?_ rfl)
        have : 6 - (10 - (s - 16)) + 4 = s - 16 := by ring
        dsimp; rw [this]; ring }, ⟨by linarith, h7⟩⟩
  · refine ⟨{
      I := Set.Ioi 20, isOpen_I := isOpen_Ioi
      fwd := fun ⟨x, y, z⟩ ↦ (x + 20, y - Real.cos (theta x), z - Real.sin (theta x))
      inv := fun ⟨a, b, c⟩ ↦ (a - 20, b + Real.cos (theta (a - 20)), c + Real.sin (theta (a - 20)))
      contDiff_fwd := (contDiff_fst.add contDiff_const).prodMk
        (((contDiff_fst.comp contDiff_snd).sub (Real.contDiff_cos.comp (contDiff_theta.comp contDiff_fst))).prodMk
          ((contDiff_snd.comp contDiff_snd).sub (Real.contDiff_sin.comp (contDiff_theta.comp contDiff_fst))))
      contDiff_inv := (contDiff_fst.sub contDiff_const).prodMk
        (((contDiff_fst.comp contDiff_snd).add
          (Real.contDiff_cos.comp (contDiff_theta.comp (contDiff_fst.sub contDiff_const)))).prodMk
          ((contDiff_snd.comp contDiff_snd).add
            (Real.contDiff_sin.comp (contDiff_theta.comp (contDiff_fst.sub contDiff_const)))))
      left_inv := fun ⟨x, y, z⟩ ↦ by
        refine Prod.ext (by ring) (Prod.ext ?_ ?_)
        · have : x + 20 - 20 = x := by ring
          dsimp; rw [this]; ring
        · have : x + 20 - 20 = x := by ring
          dsimp; rw [this]; ring
      right_inv := fun ⟨a, b, c⟩ ↦ by ext <;> dsimp <;> ring
      straight := fun s hs ↦ by
        rw [gamma_eq_piece5 (le_of_lt hs)]
        ext <;> dsimp <;> ring }, show (20 : ℝ) < s₀ by linarith⟩

-- ============================================================================
-- 3. Surface Phi : ℝ × ℝ → ℝ⁴, Z = Set.range Phi, closedness, homeomorphism
-- ============================================================================

noncomputable def PhiRaw (p : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if p.1 = 0 then (p.1, p.2, -1, 0)
  else
    let q := gShift (p.2 - (p.1 ^ 2)⁻¹)
    (p.1, p.2 + q.1, -1 + q.2.1, q.2.2)

lemma PhiRaw_fst (p : ℝ × ℝ) : (PhiRaw p).1 = p.1 := by
  unfold PhiRaw; split_ifs <;> rfl

lemma PhiRaw_eq_gamma {t u : ℝ} (ht : t ≠ 0) :
    PhiRaw (t, u) = (t, (gamma (u - (t ^ 2)⁻¹)).1 + (t ^ 2)⁻¹,
      (gamma (u - (t ^ 2)⁻¹)).2.1, (gamma (u - (t ^ 2)⁻¹)).2.2) := by
  unfold PhiRaw gShift
  rw [if_neg ht]
  refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext (by ring) rfl))

lemma PhiRaw_eq_linear_near_zero {t u u₀ : ℝ}
    (ht : |t| < (|u₀| + 2)⁻¹) (hu : |u - u₀| < 1) :
    PhiRaw (t, u) = (t, u, -1, 0) := by
  by_cases h0 : t = 0
  · unfold PhiRaw; rw [if_pos h0]
  · unfold PhiRaw; rw [if_neg h0]
    have hpos : 0 < |u₀| + 2 := by positivity
    have ht_pos : 0 < |t| := abs_pos.mpr h0
    have hinv : |u₀| + 2 < |t|⁻¹ := (lt_inv_comm₀ ht_pos hpos).mp ht
    have ht1 : |t| < 1 := ht.trans (inv_lt_one_of_one_lt₀ (by linarith [abs_nonneg u₀]))
    have hsq : |t| ^ 2 ≤ |t| := by nlinarith
    have hinv_sq : |u₀| + 2 < (t ^ 2)⁻¹ := by
      have h1 : |t|⁻¹ ≤ (|t| ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      rw [sq_abs] at h1
      exact hinv.trans_le h1
    have hu_le : u ≤ |u₀| + 1 := by
      have := (abs_lt.mp hu).2
      linarith [le_abs_self u₀]
    have hle1 : u - (t ^ 2)⁻¹ ≤ 1 := by linarith
    rw [gShift_of_le_one hle1]
    refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext (by norm_num) rfl))

lemma contDiff_PhiRaw : ContDiff ℝ ∞ PhiRaw := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, u⟩
  by_cases ht : t = 0
  · subst ht
    have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1, p.2, (-1 : ℝ), (0 : ℝ))) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
    refine hlin.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : ℝ × ℝ | |p.1| < (|u| + 2)⁻¹ ∧ |p.2 - u| < 1} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
    have hmem : (0, u) ∈ {p : ℝ × ℝ | |p.1| < (|u| + 2)⁻¹ ∧ |p.2 - u| < 1} := by
      simp [inv_pos, show (0 : ℝ) < |u| + 2 by positivity]
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact PhiRaw_eq_linear_near_zero hp.1 hp.2
  · have hinv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 ^ 2)⁻¹) (t, u) :=
      ((contDiff_fst.pow 2).contDiffAt).inv (pow_ne_zero 2 ht)
    have harg : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 - (p.1 ^ 2)⁻¹) (t, u) :=
      contDiff_snd.contDiffAt.sub hinv
    have hq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ gShift (p.2 - (p.1 ^ 2)⁻¹)) (t, u) :=
      contDiff_gShift.contDiffAt.comp _ harg
    have hf : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦
        let q := gShift (p.2 - (p.1 ^ 2)⁻¹)
        (p.1, p.2 + q.1, -1 + q.2.1, q.2.2)) (t, u) :=
      contDiff_fst.contDiffAt.prodMk
        ((contDiff_snd.contDiffAt.add (contDiff_fst.contDiffAt.comp _ hq)).prodMk
          ((contDiffAt_const.add (contDiff_fst.contDiffAt.comp _ (contDiff_snd.contDiffAt.comp _ hq))).prodMk
            (contDiff_snd.contDiffAt.comp _ (contDiff_snd.contDiffAt.comp _ hq))))
    refine hf.congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    filter_upwards [hopen.mem_nhds ht] with p hp
    unfold PhiRaw; rw [if_neg hp]

lemma PhiRaw_injective : Function.Injective PhiRaw := by
  rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ h
  have ht : t₁ = t₂ := by
    have := congr_arg Prod.fst h
    rwa [PhiRaw_fst, PhiRaw_fst] at this
  subst ht
  by_cases h0 : t₁ = 0
  · subst h0
    unfold PhiRaw at h
    simp only [↓reduceIte, Prod.mk.injEq] at h
    exact Prod.ext rfl h.2.1
  · rw [PhiRaw_eq_gamma h0, PhiRaw_eq_gamma h0] at h
    simp only [Prod.mk.injEq, add_left_inj] at h
    have hgam : gamma (u₁ - (t₁ ^ 2)⁻¹) = gamma (u₂ - (t₁ ^ 2)⁻¹) :=
      Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)
    have harg := gamma_injective hgam
    exact Prod.ext rfl (by linarith)

lemma PhiRaw_snd_bound (p : ℝ × ℝ) : |p.2| ≤ |(PhiRaw p).2.1| + 30 := by
  rcases p with ⟨t, u⟩
  by_cases h0 : t = 0
  · subst h0; unfold PhiRaw; simp
  · unfold PhiRaw; rw [if_neg h0]; dsimp
    have hgb := gShift_fst_bound (u - (t ^ 2)⁻¹)
    have htri := abs_sub (u + (gShift (u - (t ^ 2)⁻¹)).1) (gShift (u - (t ^ 2)⁻¹)).1
    have : u + (gShift (u - (t ^ 2)⁻¹)).1 - (gShift (u - (t ^ 2)⁻¹)).1 = u := by ring
    rw [this] at htri
    linarith

lemma isClosedMap_PhiRaw : IsClosedMap PhiRaw := by
  intro C hC
  rw [← isSeqClosed_iff_isClosed]
  intro seq y hmem htend
  choose p hpC hpseq using hmem
  have ht_tend : Filter.Tendsto (fun n ↦ (p n).1) Filter.atTop (𝓝 y.1) := by
    have hfst : (fun n ↦ (p n).1) = Prod.fst ∘ seq := by
      ext n; rw [Function.comp_apply, ← hpseq n, PhiRaw_fst]
    rw [hfst]
    exact (continuous_fst.tendsto y).comp htend
  have hx_tend : Filter.Tendsto (fun n ↦ (seq n).2.1) Filter.atTop (𝓝 y.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htend
  have hx_bdd : ∃ B : ℝ, ∀ n, |(seq n).2.1| ≤ B := by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hx_tend).subset_closedBall 0
    refine ⟨max B 0, fun n ↦ ?_⟩
    have := hB ⟨n, rfl⟩
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨B, hB⟩ := hx_bdd
  have ht_bdd : ∃ A : ℝ, ∀ n, |(p n).1| ≤ A := by
    obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto _ ht_tend).subset_closedBall 0
    refine ⟨max A 0, fun n ↦ ?_⟩
    have := hA ⟨n, rfl⟩
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨A, hA⟩ := ht_bdd
  have hcomp : IsCompact (Set.Icc (-A) A ×ˢ Set.Icc (-(B + 30)) (B + 30)) :=
    isCompact_Icc.prod isCompact_Icc
  have hpin : ∀ n, p n ∈ Set.Icc (-A) A ×ˢ Set.Icc (-(B + 30)) (B + 30) := by
    intro n
    refine ⟨abs_le.mp (hA n), abs_le.mp ?_⟩
    have hb1 := PhiRaw_snd_bound (p n)
    rw [hpseq n] at hb1
    linarith [hB n]
  obtain ⟨p₀, _, φ, hφ_mono, hp_tend⟩ := hcomp.tendsto_subseq hpin
  have hp₀C : p₀ ∈ C := hC.mem_of_tendsto hp_tend (Filter.Eventually.of_forall fun n ↦ hpC (φ n))
  have hPhi_tend : Filter.Tendsto (fun n ↦ PhiRaw (p (φ n))) Filter.atTop (𝓝 (PhiRaw p₀)) :=
    (contDiff_PhiRaw.continuous.tendsto p₀).comp hp_tend
  have hseq_sub : Filter.Tendsto (fun n ↦ seq (φ n)) Filter.atTop (𝓝 y) :=
    htend.comp hφ_mono.tendsto_atTop
  have heq : PhiRaw p₀ = y := by
    have hPhi_eq : (fun n ↦ PhiRaw (p (φ n))) = fun n ↦ seq (φ n) := funext fun n ↦ hpseq (φ n)
    rw [hPhi_eq] at hPhi_tend
    exact tendsto_nhds_unique hPhi_tend hseq_sub
  exact ⟨p₀, hp₀C, heq⟩

-- Lift PhiRaw to EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)
noncomputable def Phi (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  e4 (PhiRaw (e2.symm v))

def ZSet : Set (EuclideanSpace ℝ (Fin 4)) := Set.range Phi

lemma isClosedEmbedding_Phi : Topology.IsClosedEmbedding Phi := by
  have hclosed_raw : Topology.IsClosedEmbedding PhiRaw :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      contDiff_PhiRaw.continuous PhiRaw_injective isClosedMap_PhiRaw
  exact (e4.toHomeomorph.isClosedEmbedding.comp hclosed_raw).comp e2.symm.toHomeomorph.isClosedEmbedding

lemma isClosed_ZSet : IsClosed ZSet := isClosedEmbedding_Phi.isClosed_range

noncomputable def PhiHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ ZSet :=
  isClosedEmbedding_Phi.isEmbedding.toHomeomorph

@[simp] lemma PhiHomeo_coe (v : EuclideanSpace ℝ (Fin 2)) : (PhiHomeo v : EuclideanSpace ℝ (Fin 4)) = Phi v := rfl

-- ============================================================================
-- 4. Single-chart smooth manifold structure on ZSet & IsSmoothEmbedding
-- ============================================================================

noncomputable instance chartedSpaceZSet : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ZSet where
  atlas := {PhiHomeo.symm.toOpenPartialHomeomorph}
  chartAt _ := PhiHomeo.symm.toOpenPartialHomeomorph
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _

instance isManifoldZSet : IsManifold (𝓡 2) ∞ ZSet where
  compatible := by
    intro e e' he he'
    simp only [atlas] at he he'
    rcases he with rfl
    rcases he' with rfl
    exact symm_trans_mem_contDiffGroupoid _

lemma restrOpen_chart_ZSet_mem_maximalAtlas (W : Set ZSet) (hW : IsOpen W) :
    (PhiHomeo.symm.toOpenPartialHomeomorph).restrOpen W hW ∈
      IsManifold.maximalAtlas (𝓡 2) ∞ ZSet := by
  intro e he
  simp only [atlas] at he
  rcases he with rfl
  constructor
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    refine ⟨contDiffOn_id.congr fun v hv ↦ ?_, contDiffOn_id.congr fun v hv ↦ ?_⟩
    · simp [OpenPartialHomeomorph.restrOpen, PhiHomeo]
    · simp [OpenPartialHomeomorph.restrOpen, PhiHomeo]
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    refine ⟨contDiffOn_id.congr fun v hv ↦ ?_, contDiffOn_id.congr fun v hv ↦ ?_⟩
    · simp [OpenPartialHomeomorph.restrOpen, PhiHomeo]
    · simp [OpenPartialHomeomorph.restrOpen, PhiHomeo]

lemma openPartialHomeomorph_mem_maximalAtlas_euclid (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)))
    (hfwd : ContDiffOn ℝ ∞ ψ ψ.source) (hinv : ContDiffOn ℝ ∞ ψ.symm ψ.target) :
    ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) := by
  intro e he
  have he_refl : e = OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4)) := by
    simpa [atlas] using he
  subst he_refl
  constructor
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    refine ⟨?_, ?_⟩
    · simpa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] using hinv
    · simpa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using hfwd
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    refine ⟨?_, ?_⟩
    · simpa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using hfwd
    · simpa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] using hinv

lemma isSmoothEmbedding_ZSet :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (Subtype.val : ZSet → EuclideanSpace ℝ (Fin 4)) := by
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  have himm : Manifold.IsImmersionOfComplement (EuclideanSpace ℝ (Fin 2)) (𝓡 2) (𝓡 4) ∞
      (Subtype.val : ZSet → EuclideanSpace ℝ (Fin 4)) := by
    intro z
    obtain ⟨v₀, hv₀⟩ := PhiHomeo.surjective z
    subst hv₀
    rcases he2 : e2.symm v₀ with ⟨t₀, u₀⟩
    have hv₀_eq : v₀ = e2 (t₀, u₀) := by rw [← he2, e2_e2_symm]
    by_cases ht0 : t₀ = 0
    · -- Near t = 0: PhiRaw (t, u) = (t, u, -1, 0) on an open neighborhood V
      subst ht0
      let Vraw : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < (|u₀| + 2)⁻¹ ∧ |p.2 - u₀| < 1}
      have hVraw_open : IsOpen Vraw :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
      have hVraw_mem : (0, u₀) ∈ Vraw := by
        simp [Vraw, inv_pos, show (0 : ℝ) < |u₀| + 2 by positivity]
      let W : Set ZSet := PhiHomeo '' (e2 '' Vraw)
      have hW_open : IsOpen W :=
        PhiHomeo.isOpenMap _ (e2.toHomeomorph.isOpenMap _ hVraw_open)
      have hW_mem : PhiHomeo v₀ ∈ W := ⟨v₀, ⟨(0, u₀), hVraw_mem, hv₀_eq.symm⟩, rfl⟩
      let domChart := (PhiHomeo.symm.toOpenPartialHomeomorph).restrOpen W hW_open
      -- Global codomain chart: (t, x, y, z) ↦ (t, x, y + 1, z)
      let shiftHomeo : EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
        { toFun := fun v ↦ let p := e4.symm v; e4 (p.1, p.2.1, p.2.2.1 + 1, p.2.2.2)
          invFun := fun v ↦ let p := e4.symm v; e4 (p.1, p.2.1, p.2.2.1 - 1, p.2.2.2)
          left_inv := fun v ↦ by dsimp; rw [e4_symm_e4]; simp
          right_inv := fun v ↦ by dsimp; rw [e4_symm_e4]; simp
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      let codChart := shiftHomeo.toOpenPartialHomeomorph
      have hcod_mem : codChart ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) := by
        apply openPartialHomeomorph_mem_maximalAtlas_euclid
        · refine (e4.contDiff.comp ?_).contDiffOn
          have hs : ContDiff ℝ ∞ e4.symm := e4.symm.contDiff
          exact (contDiff_fst.comp hs).prodMk
            ((contDiff_fst.comp (contDiff_snd.comp hs)).prodMk
              (((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hs))).add contDiff_const).prodMk
                (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp hs)))))
        · refine (e4.contDiff.comp ?_).contDiffOn
          have hs : ContDiff ℝ ∞ e4.symm := e4.symm.contDiff
          exact (contDiff_fst.comp hs).prodMk
            ((contDiff_fst.comp (contDiff_snd.comp hs)).prodMk
              (((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hs))).sub contDiff_const).prodMk
                (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp hs)))))
      refine Manifold.IsImmersionAtOfComplement.mk_of_charts e22 domChart codChart
        ⟨Set.mem_univ _, hW_mem⟩ (Set.mem_univ _)
        (restrOpen_chart_ZSet_mem_maximalAtlas W hW_open) hcod_mem
        (fun _ _ ↦ Set.mem_univ _) ?_
      intro v hv
      have hv_mem : PhiHomeo v ∈ W := by
        simpa [domChart, OpenPartialHomeomorph.restrOpen, OpenPartialHomeomorph.extend] using hv
      rcases hv_mem with ⟨v', ⟨⟨t, u⟩, hp, rfl⟩, hv'eq⟩
      have hveq : v = e2 (t, u) := (PhiHomeo.injective hv'eq).symm
      subst hveq
      have hlin := PhiRaw_eq_linear_near_zero hp.1 hp.2
      have hdom : (domChart.extend (𝓡 2)).symm (e2 (t, u)) = PhiHomeo (e2 (t, u)) := rfl
      have hcod : ∀ w, codChart.extend (𝓡 4) w = shiftHomeo w := fun _ ↦ rfl
      change codChart.extend (𝓡 4) ((domChart.extend (𝓡 2)).symm (e2 (t, u))).1 = e22 (e2 (t, u), 0)
      rw [hdom, hcod, PhiHomeo_coe, e22_mk_zero]
      change e4 ((e4.symm (Phi (e2 (t, u)))).1, (e4.symm (Phi (e2 (t, u)))).2.1,
        (e4.symm (Phi (e2 (t, u)))).2.2.1 + 1, (e4.symm (Phi (e2 (t, u)))).2.2.2) = e4 (t, u, 0, 0)
      simp only [Phi, e2_symm_e2, e4_symm_e4, hlin]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by norm_num) rfl))
    · -- Away from t = 0: use StraightChart C around s₀ = u₀ - 1/t₀²
      obtain ⟨C, hCs₀⟩ := exists_straightChart (u₀ - (t₀ ^ 2)⁻¹)
      let Vraw : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 - (p.1 ^ 2)⁻¹ ∈ C.I}
      have hVraw_open : IsOpen Vraw := by
        have h1 : IsOpen {p : ℝ × ℝ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
        have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 - (p.1 ^ 2)⁻¹) {p : ℝ × ℝ | p.1 ≠ 0} :=
          continuousOn_snd.sub ((continuousOn_fst.pow 2).inv₀ fun p hp ↦ pow_ne_zero 2 hp)
        exact hcont.isOpen_inter_preimage h1 C.isOpen_I
      have hVraw_mem : (t₀, u₀) ∈ Vraw := ⟨ht0, hCs₀⟩
      let W : Set ZSet := PhiHomeo '' (e2 '' Vraw)
      have hW_open : IsOpen W :=
        PhiHomeo.isOpenMap _ (e2.toHomeomorph.isOpenMap _ hVraw_open)
      have hW_mem : PhiHomeo v₀ ∈ W := ⟨v₀, ⟨(t₀, u₀), hVraw_mem, hv₀_eq.symm⟩, rfl⟩
      let domChart := (PhiHomeo.symm.toOpenPartialHomeomorph).restrOpen W hW_open
      -- Codomain chart on {t ≠ 0} × ℝ³
      let U4 : Set (EuclideanSpace ℝ (Fin 4)) := {v | (e4.symm v).1 ≠ 0}
      have hU4_open : IsOpen U4 := isOpen_ne.preimage (continuous_fst.comp e4.symm.continuous)
      let fwd4 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v ↦
        let p := e4.symm v
        let q := C.fwd (p.2.1 - (p.1 ^ 2)⁻¹, p.2.2.1, p.2.2.2)
        e4 (p.1, q.1 + (p.1 ^ 2)⁻¹, q.2.1, q.2.2)
      let inv4 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v ↦
        let p := e4.symm v
        let q := C.inv (p.2.1 - (p.1 ^ 2)⁻¹, p.2.2.1, p.2.2.2)
        e4 (p.1, q.1 + (p.1 ^ 2)⁻¹, q.2.1, q.2.2)
      have hfwd4_cd : ContDiffOn ℝ ∞ fwd4 U4 := by
        have hs : ContDiffOn ℝ ∞ e4.symm U4 := e4.symm.contDiff.contDiffOn
        have ht : ContDiffOn ℝ ∞ (fun v ↦ (e4.symm v).1) U4 := contDiffOn_fst.comp hs (Set.mapsTo_univ _ _)
        have hinvt : ContDiffOn ℝ ∞ (fun v ↦ ((e4.symm v).1 ^ 2)⁻¹) U4 :=
          (ht.pow 2).inv fun v hv ↦ pow_ne_zero 2 hv
        have hx : ContDiffOn ℝ ∞ (fun v ↦ (e4.symm v).2.1) U4 :=
          (contDiff_fst.comp contDiff_snd).contDiffOn.comp hs (Set.mapsTo_univ _ _)
        have hy : ContDiffOn ℝ ∞ (fun v ↦ (e4.symm v).2.2.1) U4 :=
          (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.comp hs (Set.mapsTo_univ _ _)
        have hz : ContDiffOn ℝ ∞ (fun v ↦ (e4.symm v).2.2.2) U4 :=
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.comp hs (Set.mapsTo_univ _ _)
        have hq : ContDiffOn ℝ ∞ (fun v ↦ C.fwd ((e4.symm v).2.1 - ((e4.symm v).1 ^ 2)⁻¹,
            (e4.symm v).2.2.1, (e4.symm v).2.2.2)) U4 :=
          C.contDiff_fwd.contDiffOn.comp ((hx.sub hinvt).prodMk (hy.prodMk hz)) (Set.mapsTo_univ _ _)
        exact e4.contDiff.contDiffOn.comp
          (ht.prodMk (((contDiffOn_fst.comp hq (Set.mapsTo_univ _ _)).add hinvt).prodMk
            (((contDiff_fst.comp contDiff_snd).contDiffOn.comp hq (Set.mapsTo_univ _ _)).prodMk
              ((contDiff_snd.comp contDiff_snd).contDiffOn.comp hq (Set.mapsTo_univ _ _)))))
          (Set.mapsTo_univ _ _)
      have hinv4_cd : ContDiffOn ℝ ∞ inv4 U4 := by
        have hs : ContDiffOn ℝ ∞ e4.symm U4 := e4.symm.contDiff.contDiffOn
        have ht : ContDiffOn ℝ ∞ (fun v ↦ (e4.symm v).1) U4 := contDiffOn_fst.comp hs (Set.mapsTo_univ _ _)
        have hinvt : ContDiffOn ℝ ∞ (fun v ↦ ((e4.symm v).1 ^ 2)⁻¹) U4 :=
          (ht.pow 2).inv fun v hv ↦ pow_ne_zero 2 hv
        have hx : ContDiffOn ℝ ∞ (fun v ↦ (e4.symm v).2.1) U4 :=
          (contDiff_fst.comp contDiff_snd).contDiffOn.comp hs (Set.mapsTo_univ _ _)
        have hy : ContDiffOn ℝ ∞ (fun v ↦ (e4.symm v).2.2.1) U4 :=
          (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.comp hs (Set.mapsTo_univ _ _)
        have hz : ContDiffOn ℝ ∞ (fun v ↦ (e4.symm v).2.2.2) U4 :=
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.comp hs (Set.mapsTo_univ _ _)
        have hq : ContDiffOn ℝ ∞ (fun v ↦ C.inv ((e4.symm v).2.1 - ((e4.symm v).1 ^ 2)⁻¹,
            (e4.symm v).2.2.1, (e4.symm v).2.2.2)) U4 :=
          C.contDiff_inv.contDiffOn.comp ((hx.sub hinvt).prodMk (hy.prodMk hz)) (Set.mapsTo_univ _ _)
        exact e4.contDiff.contDiffOn.comp
          (ht.prodMk (((contDiffOn_fst.comp hq (Set.mapsTo_univ _ _)).add hinvt).prodMk
            (((contDiff_fst.comp contDiff_snd).contDiffOn.comp hq (Set.mapsTo_univ _ _)).prodMk
              ((contDiff_snd.comp contDiff_snd).contDiffOn.comp hq (Set.mapsTo_univ _ _)))))
          (Set.mapsTo_univ _ _)
      let codChart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
        { toFun := fwd4
          invFun := inv4
          source := U4
          target := U4
          map_source' := fun v hv ↦ by simpa [U4, fwd4] using hv
          map_target' := fun v hv ↦ by simpa [U4, inv4] using hv
          left_inv' := fun v _ ↦ by
            simp only [inv4, fwd4, e4_symm_e4, add_sub_cancel_right]
            rw [C.left_inv]
            simp
          right_inv' := fun v _ ↦ by
            simp only [inv4, fwd4, e4_symm_e4, add_sub_cancel_right]
            rw [C.right_inv]
            simp
          open_source := hU4_open
          open_target := hU4_open
          continuousOn_toFun := hfwd4_cd.continuousOn
          continuousOn_invFun := hinv4_cd.continuousOn }
      have hcod_mem : codChart ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) :=
        openPartialHomeomorph_mem_maximalAtlas_euclid codChart hfwd4_cd hinv4_cd
      have hsrc : domChart.source ⊆ Subtype.val ⁻¹' codChart.source := by
        rintro z' ⟨_, ⟨v', ⟨⟨t, u⟩, hp, rfl⟩, hv'eq⟩⟩
        rw [← hv'eq]
        simp only [Set.mem_preimage, codChart, U4, Set.mem_ofPred_eq, PhiHomeo_coe, Phi,
          e2_symm_e2, e4_symm_e4, PhiRaw_eq_gamma hp.1]
        exact hp.1
      refine Manifold.IsImmersionAtOfComplement.mk_of_charts e22 domChart codChart
        ⟨Set.mem_univ _, hW_mem⟩ (hsrc ⟨Set.mem_univ _, hW_mem⟩)
        (restrOpen_chart_ZSet_mem_maximalAtlas W hW_open) hcod_mem hsrc ?_
      intro v hv
      have hv_mem : PhiHomeo v ∈ W := by
        simpa [domChart, OpenPartialHomeomorph.restrOpen, OpenPartialHomeomorph.extend] using hv
      rcases hv_mem with ⟨v', ⟨⟨t, u⟩, hp, rfl⟩, hv'eq⟩
      have hveq : v = e2 (t, u) := (PhiHomeo.injective hv'eq).symm
      subst hveq
      have hdom : (domChart.extend (𝓡 2)).symm (e2 (t, u)) = PhiHomeo (e2 (t, u)) := rfl
      have hcod : ∀ w, codChart.extend (𝓡 4) w = fwd4 w := fun _ ↦ rfl
      change codChart.extend (𝓡 4) ((domChart.extend (𝓡 2)).symm (e2 (t, u))).1 = e22 (e2 (t, u), 0)
      rw [hdom, hcod, PhiHomeo_coe, e22_mk_zero]
      simp only [fwd4, Phi, e2_symm_e2, e4_symm_e4, PhiRaw_eq_gamma hp.1, add_sub_cancel_right]
      have hst := C.straight (u - (t ^ 2)⁻¹) hp.2
      rw [hst]
      congr 1; refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl rfl))
  exact himm.isImmersion

-- ============================================================================
-- 5. Bundle projection f : ℝ⁴ → ℝ¹ and OMA.S_mo_304217.IsSmoothFiberBundle for f and f|_Z
-- ============================================================================

noncomputable def fProj : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 1) :=
  fun v ↦ e1 (e4.symm v).1

lemma isSmoothFiberBundle_fProj : OMA.S_mo_304217.IsSmoothFiberBundle 4 1 fProj := by
  have hf_cont : Continuous fProj := e1.continuous.comp (continuous_fst.comp e4.symm.continuous)
  refine ⟨hf_cont, fun x ↦ ?_⟩
  let U1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) := ⊤
  refine ⟨U1, trivial, 3, EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, ?_⟩
  · let U4 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) := ⟨fProj ⁻¹' U1, U1.2.preimage hf_cont⟩
    let lin : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) :=
      e4.symm.trans (e1.prodCongr e3)
    refine {
      toFun := fun p ↦ (⟨(lin p.1).1, Set.mem_univ _⟩, (lin p.1).2)
      invFun := fun q ↦ ⟨lin.symm (q.1.1, q.2), Set.mem_univ _⟩
      left_inv := fun p ↦ Subtype.ext (by simp)
      right_inv := fun ⟨⟨a, _⟩, b⟩ ↦ by ext <;> simp
      contMDiff_toFun := by
        have h1 : ContMDiff (𝓡 4) (𝓡 1) ∞ (fun p : U4 ↦ (lin p.1).1) :=
          ((contDiff_fst.comp lin.contDiff).contMDiff).comp (contMDiff_subtype_val (U := U4))
        have h2 : ContMDiff (𝓡 4) (𝓡 3) ∞ (fun p : U4 ↦ (lin p.1).2) :=
          ((contDiff_snd.comp lin.contDiff).contMDiff).comp (contMDiff_subtype_val (U := U4))
        exact ((ContMDiff.subtypeVal_comp_iff U1 (fun p : U4 ↦ (⟨(lin p.1).1, Set.mem_univ _⟩ : U1))).mp h1).prodMk h2
      contMDiff_invFun := by
        refine (ContMDiff.subtypeVal_comp_iff U4
          (fun q : U1 × EuclideanSpace ℝ (Fin 3) ↦ (⟨lin.symm (q.1.1, q.2), Set.mem_univ _⟩ : U4))).mp ?_
        have hpair : ContMDiff ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞
            (fun q : U1 × EuclideanSpace ℝ (Fin 3) ↦ (q.1.1, q.2)) :=
          ((contMDiff_subtype_val (U := U1)).comp contMDiff_fst).prodMk contMDiff_snd
        have hlin : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 4) ∞ lin.symm := by
          intro p
          rw [contMDiffAt_iff]
          refine ⟨lin.symm.continuous.continuousAt, ?_⟩
          refine lin.symm.contDiff.contDiffWithinAt.congr (fun q _ ↦ ?_) ?_ <;>
            simp [extChartAt, chartAt_self_eq]
        exact hlin.comp hpair }
  · intro p; rfl

lemma isSmoothFiberBundle_fProj_ZSet :
    OMA.S_mo_304217.IsSmoothFiberBundle 2 1 (fun z : ZSet ↦ fProj z.1) := by
  have hf_cont : Continuous (fun z : ZSet ↦ fProj z.1) :=
    (e1.continuous.comp (continuous_fst.comp e4.symm.continuous)).comp continuous_subtype_val
  refine ⟨hf_cont, fun x ↦ ?_⟩
  let U1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) := ⊤
  refine ⟨U1, trivial, 1, EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, ?_⟩
  · let UZ : TopologicalSpace.Opens ZSet := ⟨(fun z : ZSet ↦ fProj z.1) ⁻¹' U1, U1.2.preimage hf_cont⟩
    let lin : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      e2.symm.trans (e1.prodCongr e1)
    have hPhi_symm_mdiff : ContMDiff (𝓡 2) (𝓡 2) ∞ PhiHomeo.symm := by
      intro z
      rw [contMDiffAt_iff]
      refine ⟨PhiHomeo.symm.continuous.continuousAt, ?_⟩
      refine contDiffWithinAt_id.congr (fun v _ ↦ ?_) ?_ <;>
        simp [extChartAt, chartAt, chartAt_self_eq, PhiHomeo]
    have hPhi_mdiff : ContMDiff (𝓡 2) (𝓡 2) ∞ PhiHomeo := by
      intro v
      rw [contMDiffAt_iff]
      refine ⟨PhiHomeo.continuous.continuousAt, ?_⟩
      refine contDiffWithinAt_id.congr (fun w _ ↦ ?_) ?_ <;>
        simp [extChartAt, chartAt, chartAt_self_eq, PhiHomeo.symm_apply_apply]
    refine {
      toFun := fun p ↦ (⟨(lin (PhiHomeo.symm p.1)).1, Set.mem_univ _⟩, (lin (PhiHomeo.symm p.1)).2)
      invFun := fun q ↦ ⟨PhiHomeo (lin.symm (q.1.1, q.2)), Set.mem_univ _⟩
      left_inv := fun p ↦ Subtype.ext (by simp)
      right_inv := fun ⟨⟨a, _⟩, b⟩ ↦ by ext <;> simp
      contMDiff_toFun := by
        have h1 : ContMDiff (𝓡 2) (𝓡 1) ∞ (fun p : UZ ↦ (lin (PhiHomeo.symm p.1)).1) :=
          ((contDiff_fst.comp lin.contDiff).contMDiff).comp
            (hPhi_symm_mdiff.comp (contMDiff_subtype_val (U := UZ)))
        have h2 : ContMDiff (𝓡 2) (𝓡 1) ∞ (fun p : UZ ↦ (lin (PhiHomeo.symm p.1)).2) :=
          ((contDiff_snd.comp lin.contDiff).contMDiff).comp
            (hPhi_symm_mdiff.comp (contMDiff_subtype_val (U := UZ)))
        exact ((ContMDiff.subtypeVal_comp_iff U1
          (fun p : UZ ↦ (⟨(lin (PhiHomeo.symm p.1)).1, Set.mem_univ _⟩ : U1))).mp h1).prodMk h2
      contMDiff_invFun := by
        refine (ContMDiff.subtypeVal_comp_iff UZ
          (fun q : U1 × EuclideanSpace ℝ (Fin 1) ↦ (⟨PhiHomeo (lin.symm (q.1.1, q.2)), Set.mem_univ _⟩ : UZ))).mp ?_
        have hpair : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
            (fun q : U1 × EuclideanSpace ℝ (Fin 1) ↦ (q.1.1, q.2)) :=
          ((contMDiff_subtype_val (U := U1)).comp contMDiff_fst).prodMk contMDiff_snd
        have hlin : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ lin.symm := by
          intro p
          rw [contMDiffAt_iff]
          refine ⟨lin.symm.continuous.continuousAt, ?_⟩
          refine lin.symm.contDiff.contDiffWithinAt.congr (fun q _ ↦ ?_) ?_ <;>
            simp [extChartAt, chartAt_self_eq]
        exact hPhi_mdiff.comp (hlin.comp hpair) }
  · intro p
    obtain ⟨v, hv⟩ := PhiHomeo.surjective p.1
    rcases he2 : e2.symm v with ⟨t, u⟩
    have hv' : v = e2 (t, u) := by rw [← he2, e2_e2_symm]
    have hp1 : p.1 = PhiHomeo (e2 (t, u)) := by rw [← hv, hv']
    change e1 (e2.symm (PhiHomeo.symm p.1)).1 = e1 (e4.symm p.1.1).1
    rw [hp1, PhiHomeo.symm_apply_apply]
    change e1 (e2.symm (e2 (t, u))).1 = e1 (e4.symm (Phi (e2 (t, u)))).1
    simp only [Phi, e2_symm_e2, e4_symm_e4, PhiRaw_fst]

section CoveringProof

open scoped unitInterval

-- ============================================================================
-- 1. S₃ permutations
-- ============================================================================

def tau0 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def tau1 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
def tau2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def omega : Equiv.Perm (Fin 3) := tau2 * tau1
def omegaInv : Equiv.Perm (Fin 3) := tau0 * tau1

lemma tau0_mul_tau0 : tau0 * tau0 = 1 := by decide
lemma tau1_mul_tau1 : tau1 * tau1 = 1 := by decide
lemma tau2_mul_tau2 : tau2 * tau2 = 1 := by decide
lemma omega_mul_omegaInv : omega * omegaInv = 1 := by decide
lemma omegaInv_mul_omega : omegaInv * omega = 1 := by decide
noncomputable def homeomorphOfCoveringLift {E₁ E₂ X₁ X₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace X₁] [TopologicalSpace X₂]
    {p₁ : E₁ → X₁} {p₂ : E₂ → X₂} (cov₁ : IsCoveringMap p₁) (cov₂ : IsCoveringMap p₂)
    (hX : X₁ ≃ₜ X₂) (f : E₁ → E₂) (hf_cont : Continuous f) (hf_bij : Function.Bijective f)
    (hcomm : ∀ e, p₂ (f e) = hX (p₁ e)) : E₁ ≃ₜ E₂ :=
  let eqv := Equiv.ofBijective f hf_bij
  have hopen : IsOpenMap f := by
    intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨e, heV, rfl⟩
    obtain ⟨φ₁, heφ₁, hφ₁⟩ := cov₁.isLocalHomeomorph e
    obtain ⟨φ₂, hfeφ₂, hφ₂⟩ := cov₂.isLocalHomeomorph (f e)
    let W : Set E₁ := V ∩ φ₁.source ∩ f ⁻¹' φ₂.source
    have hW_open : IsOpen W := (hV.inter φ₁.open_source).inter (φ₂.open_source.preimage hf_cont)
    have heW : e ∈ W := ⟨⟨heV, heφ₁⟩, hfeφ₂⟩
    have hW_sub : W ⊆ φ₁.source := fun _ h ↦ h.1.2
    have hp₁W_open : IsOpen (p₁ '' W) := by
      have : p₁ '' W = φ₁ '' W := by rw [← hφ₁]
      rw [this]
      exact φ₁.isOpen_image_of_subset_source hW_open hW_sub
    let O : Set X₂ := hX '' (p₁ '' W)
    have hO_open : IsOpen O := hX.isOpenMap _ hp₁W_open
    let N : Set E₂ := φ₂.source ∩ p₂ ⁻¹' O
    have hN_open : IsOpen N := φ₂.open_source.inter (hO_open.preimage cov₂.continuous)
    have hfeN : f e ∈ N := ⟨hfeφ₂, ⟨p₁ e, ⟨e, heW, rfl⟩, (hcomm e).symm⟩⟩
    refine Filter.mem_of_superset (hN_open.mem_nhds hfeN) ?_
    rintro y' ⟨hy'φ₂, x', ⟨e', he'W, rfl⟩, hx'eq⟩
    have heq : φ₂ y' = φ₂ (f e') := by
      rw [← hφ₂, ← hx'eq, hcomm e']
    have hy'_eq : y' = f e' := φ₂.injOn hy'φ₂ he'W.2 heq
    exact ⟨e', he'W.1.1, hy'_eq.symm⟩
  { toEquiv := eqv
    continuous_toFun := hf_cont
    continuous_invFun := by
      rw [continuous_def]
      intro V hV
      have hpre : eqv.invFun ⁻¹' V = f '' V := by
        ext y
        constructor
        · intro hy
          exact ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩
        · rintro ⟨e, heV, rfl⟩
          change eqv.symm (eqv e) ∈ V
          rw [eqv.symm_apply_apply]; exact heV
      rw [hpre]
      exact hopen V hV }

-- ============================================================================
-- 3. 2D 3-punctured plane P3 and its 3-sheeted covering P3Cov
-- ============================================================================

def inP3 (p : ℝ × ℝ) : Prop := p ≠ (-1, 0) ∧ p ≠ (1, 0) ∧ p ≠ (3, 0)
abbrev P3 := {p : ℝ × ℝ // inP3 p}

def P3U : Fin 3 → Set P3
  | 0 => {p | ¬ (p.1.2 = 0 ∧ (p.1.1 ≤ -1 ∨ (1 ≤ p.1.1 ∧ p.1.1 ≤ 3)))}
  | 1 => {p | p.1.1 < -1}
  | 2 => {p | 1 < p.1.1 ∧ p.1.1 < 3}

noncomputable def P3g (i j : Fin 3) (p : P3) : Equiv.Perm (Fin 3) :=
  match i, j with
  | 0, 1 => if 0 < p.1.2 then 1 else tau0
  | 1, 0 => if 0 < p.1.2 then 1 else tau0
  | 0, 2 => if 0 < p.1.2 then 1 else tau2
  | 2, 0 => if 0 < p.1.2 then 1 else tau2
  | _, _ => 1

noncomputable def P3Cocycle : CocycleData P3 (Fin 3) where
  U := P3U
  isOpen_U := fun i ↦ by
    fin_cases i
    · change IsOpen ({p : P3 | p.1.2 = 0 ∧ (p.1.1 ≤ -1 ∨ (1 ≤ p.1.1 ∧ p.1.1 ≤ 3))}ᶜ)
      rw [isOpen_compl_iff]
      have hz : IsClosed {p : P3 | p.1.2 = 0} :=
        isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
      have hy1 : IsClosed {p : P3 | p.1.1 ≤ -1} :=
        isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const
      have hy2 : IsClosed {p : P3 | 1 ≤ p.1.1 ∧ p.1.1 ≤ 3} :=
        (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).inter
          (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const)
      exact hz.inter (hy1.union hy2)
    · exact isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
    · exact (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const)
  cover := fun ⟨⟨y, z⟩, hp⟩ ↦ by
    by_cases h0 : ¬ (z = 0 ∧ (y ≤ -1 ∨ (1 ≤ y ∧ y ≤ 3)))
    · exact ⟨0, h0⟩
    · push Not at h0
      rcases h0 with ⟨rfl, hy | ⟨hy1, hy3⟩⟩
      · refine ⟨1, lt_of_le_of_ne hy fun heq ↦ hp.1 (Prod.ext heq rfl)⟩
      · refine ⟨2, lt_of_le_of_ne hy1 fun heq ↦ hp.2.1 (Prod.ext heq.symm rfl),
          lt_of_le_of_ne hy3 fun heq ↦ hp.2.2 (Prod.ext heq rfl)⟩
  g := P3g
  locConst := fun i j p hi hj ↦ by
    have hhelper : ∀ (c : Equiv.Perm (Fin 3)) (hz : p.1.2 ≠ 0),
        ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W,
          (if 0 < q.1.2 then (1 : Equiv.Perm (Fin 3)) else c) = (if 0 < p.1.2 then 1 else c) := by
      intro c hz
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · refine ⟨{q : P3 | q.1.2 < 0}, isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const, hlt,
          fun q (hq : q.1.2 < 0) ↦ by rw [if_neg (not_lt.mpr hq.le), if_neg (not_lt.mpr hlt.le)]⟩
      · refine ⟨{q : P3 | 0 < q.1.2}, isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val), hgt,
          fun q (hq : 0 < q.1.2) ↦ by rw [if_pos hq, if_pos hgt]⟩
    fin_cases i <;> fin_cases j
    all_goals try exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ ↦ rfl⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau0 (fun h0 ↦ hi ⟨h0, Or.inl (le_of_lt hj)⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau2 (fun h0 ↦ hi ⟨h0, Or.inr ⟨le_of_lt hj.1, le_of_lt hj.2⟩⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau0 (fun h0 ↦ hj ⟨h0, Or.inl (le_of_lt hi)⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau2 (fun h0 ↦ hj ⟨h0, Or.inr ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
  g_self := fun i _ _ ↦ by fin_cases i <;> rfl
  g_comp := fun i j k p hi hj hk ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals try (dsimp [P3g]; split_ifs <;> simp [tau0_mul_tau0, tau2_mul_tau2])
    all_goals (exfalso; dsimp [P3U] at hi hj hk; linarith)

abbrev P3Cov := P3Cocycle.Total
noncomputable abbrev pi3 : P3Cov → P3 := P3Cocycle.proj
lemma cov3 : IsCoveringMap pi3 := P3Cocycle.isCoveringMap

-- ============================================================================
-- 4. Braid rotation Rtwist and R3piHomeo : P3 ≃ₜ P3
-- ============================================================================

noncomputable def rot2 (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos α - p.2 * Real.sin α, p.1 * Real.sin α + p.2 * Real.cos α)

lemma rot2_zero (p : ℝ × ℝ) : rot2 0 p = p := by
  simp [rot2]

lemma rot2_add (α β : ℝ) (p : ℝ × ℝ) : rot2 (α + β) p = rot2 α (rot2 β p) := by
  unfold rot2
  rw [Real.cos_add, Real.sin_add]
  refine Prod.ext (by ring) (by ring)

lemma rot2_norm_sq (α : ℝ) (p : ℝ × ℝ) :
    (rot2 α p).1 ^ 2 + (rot2 α p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  unfold rot2; dsimp
  have h := Real.sin_sq_add_cos_sq α
  nlinarith

lemma rot2_three_pi (p : ℝ × ℝ) : rot2 (3 * Real.pi) p = (-p.1, -p.2) := by
  have hc : Real.cos (3 * Real.pi) = -1 := by
    have : (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi, Real.cos_pi]
  have hs : Real.sin (3 * Real.pi) = 0 := by
    have : (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_pi]
  unfold rot2; rw [hc, hs]; refine Prod.ext (by ring) (by ring)

noncomputable def chi (r2 : ℝ) : ℝ :=
  1 - Real.smoothTransition ((r2 - 2) / 2)

lemma chi_of_le_two {r2 : ℝ} (h : r2 ≤ 2) : chi r2 = 1 := by
  unfold chi; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma chi_of_four_le {r2 : ℝ} (h : 4 ≤ r2) : chi r2 = 0 := by
  unfold chi; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma continuous_chi : Continuous chi :=
  continuous_const.sub ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
    ((continuous_id.sub continuous_const).div_const 2))

noncomputable def Rtwist (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  rot2 (α * chi (p.1 ^ 2 + p.2 ^ 2)) p

lemma continuous_Rtwist : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ Rtwist q.1 q.2) := by
  unfold Rtwist rot2
  have hα : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ q.1 * chi (q.2.1 ^ 2 + q.2.2 ^ 2)) :=
    continuous_fst.mul (continuous_chi.comp
      (((continuous_fst.comp continuous_snd).pow 2).add ((continuous_snd.comp continuous_snd).pow 2)))
  exact (((continuous_fst.comp continuous_snd).mul (Real.continuous_cos.comp hα)).sub
    ((continuous_snd.comp continuous_snd).mul (Real.continuous_sin.comp hα))).prodMk
    (((continuous_fst.comp continuous_snd).mul (Real.continuous_sin.comp hα)).add
      ((continuous_snd.comp continuous_snd).mul (Real.continuous_cos.comp hα)))

lemma Rtwist_norm_sq (α : ℝ) (p : ℝ × ℝ) :
    (Rtwist α p).1 ^ 2 + (Rtwist α p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  rot2_norm_sq _ p

lemma Rtwist_zero (p : ℝ × ℝ) : Rtwist 0 p = p := by
  unfold Rtwist; rw [zero_mul, rot2_zero]

lemma Rtwist_add (α β : ℝ) (p : ℝ × ℝ) : Rtwist (α + β) p = Rtwist α (Rtwist β p) := by
  unfold Rtwist
  rw [rot2_norm_sq, add_mul, rot2_add]

lemma Rtwist_of_le_two {α : ℝ} {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≤ 2) :
    Rtwist α p = rot2 α p := by
  unfold Rtwist; rw [chi_of_le_two h, mul_one]

lemma Rtwist_of_four_le {α : ℝ} {p : ℝ × ℝ} (h : 4 ≤ p.1 ^ 2 + p.2 ^ 2) :
    Rtwist α p = p := by
  unfold Rtwist; rw [chi_of_four_le h, mul_zero, rot2_zero]

lemma Rtwist_three_pi_inP3 {p : ℝ × ℝ} (hp : inP3 p) : inP3 (Rtwist (3 * Real.pi) p) := by
  by_cases h2 : p.1 ^ 2 + p.2 ^ 2 ≤ 2
  · rw [Rtwist_of_le_two h2, rot2_three_pi]
    refine ⟨fun h ↦ hp.2.1 (Prod.ext (by linarith [congr_arg Prod.fst h]) (by linarith [congr_arg Prod.snd h])),
      fun h ↦ hp.1 (Prod.ext (by linarith [congr_arg Prod.fst h]) (by linarith [congr_arg Prod.snd h])),
      fun h ↦ ?_⟩
    have h1 := congr_arg Prod.fst h
    have h2' := congr_arg Prod.snd h
    dsimp at h1 h2'
    nlinarith
  · have h2 : 2 < p.1 ^ 2 + p.2 ^ 2 := not_le.mp h2
    have hnorm := Rtwist_norm_sq (3 * Real.pi) p
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h] at hnorm; norm_num at hnorm; linarith
    · rw [h] at hnorm; norm_num at hnorm; linarith
    · have h9 : 4 ≤ p.1 ^ 2 + p.2 ^ 2 := by rw [← hnorm, h]; norm_num
      rw [Rtwist_of_four_le h9] at h
      exact hp.2.2 h

lemma Rtwist_neg_three_pi_inP3 {p : ℝ × ℝ} (hp : inP3 p) : inP3 (Rtwist (-(3 * Real.pi)) p) := by
  have h1 : Rtwist (-(3 * Real.pi)) p = Rtwist (3 * Real.pi) p ∨ 2 < p.1 ^ 2 + p.2 ^ 2 := by
    by_cases h2 : p.1 ^ 2 + p.2 ^ 2 ≤ 2
    · left
      rw [Rtwist_of_le_two h2, Rtwist_of_le_two h2, rot2_three_pi]
      have hc : Real.cos (-(3 * Real.pi)) = -1 := by
        rw [Real.cos_neg]; have : (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, Real.cos_pi]
      have hs : Real.sin (-(3 * Real.pi)) = 0 := by
        rw [Real.sin_neg]; have : (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi, Real.sin_pi, neg_zero]
      unfold rot2; rw [hc, hs]; refine Prod.ext (by ring) (by ring)
    · right; linarith
  rcases h1 with heq | h2
  · rw [heq]; exact Rtwist_three_pi_inP3 hp
  · have hnorm := Rtwist_norm_sq (-(3 * Real.pi)) p
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h] at hnorm; norm_num at hnorm; linarith
    · rw [h] at hnorm; norm_num at hnorm; linarith
    · have h9 : 4 ≤ p.1 ^ 2 + p.2 ^ 2 := by rw [← hnorm, h]; norm_num
      rw [Rtwist_of_four_le h9] at h
      exact hp.2.2 h

noncomputable def R3piHomeo : P3 ≃ₜ P3 where
  toFun p := ⟨Rtwist (3 * Real.pi) p.1, Rtwist_three_pi_inP3 p.2⟩
  invFun p := ⟨Rtwist (-(3 * Real.pi)) p.1, Rtwist_neg_three_pi_inP3 p.2⟩
  left_inv p := Subtype.ext (by dsimp; rw [← Rtwist_add, neg_add_cancel, Rtwist_zero])
  right_inv p := Subtype.ext (by dsimp; rw [← Rtwist_add, add_neg_cancel, Rtwist_zero])
  continuous_toFun := Continuous.subtype_mk
    (continuous_Rtwist.comp (continuous_const.prodMk continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_Rtwist.comp (continuous_const.prodMk continuous_subtype_val)) _

-- ============================================================================
-- 5. Explicit lift R3piLift : P3Cov ≃ₜ P3Cov covering R3piHomeo
-- ============================================================================

-- 5a. Inner disk lift on U_in = {r² < 2}
def Uin : Set P3 := {p | p.1.1 ^ 2 + p.1.2 ^ 2 < 2}
def Uann : Set P3 := {p | (3 / 2 : ℝ) < p.1.1 ^ 2 + p.1.2 ^ 2 ∧ p.1.1 ^ 2 + p.1.2 ^ 2 < 5}
def Uout : Set P3 := {p | 4 < p.1.1 ^ 2 + p.1.2 ^ 2}

lemma isOpen_Uin : IsOpen Uin :=
  isOpen_lt (((continuous_fst.comp continuous_subtype_val).pow 2).add
    ((continuous_snd.comp continuous_subtype_val).pow 2)) continuous_const

lemma isOpen_Uann : IsOpen Uann :=
  (isOpen_lt continuous_const (((continuous_fst.comp continuous_subtype_val).pow 2).add
    ((continuous_snd.comp continuous_subtype_val).pow 2))).inter
  (isOpen_lt (((continuous_fst.comp continuous_subtype_val).pow 2).add
    ((continuous_snd.comp continuous_subtype_val).pow 2)) continuous_const)

lemma isOpen_Uout : IsOpen Uout :=
  isOpen_lt continuous_const (((continuous_fst.comp continuous_subtype_val).pow 2).add
    ((continuous_snd.comp continuous_subtype_val).pow 2))

lemma R3piHomeo_Uin_eq {p : P3} (hp : p ∈ Uin) :
    (R3piHomeo p).1 = (-p.1.1, -p.1.2) := by
  change Rtwist (3 * Real.pi) p.1 = (-p.1.1, -p.1.2)
  rw [Rtwist_of_le_two (le_of_lt hp), rot2_three_pi]

lemma R3piHomeo_mem_U0 {p : P3} (hp : p ∈ Uin) (h0 : p ∈ P3U 0) : R3piHomeo p ∈ P3U 0 := by
  rw [P3U]; intro ⟨hz, hy⟩
  rw [R3piHomeo_Uin_eq hp] at hz hy
  dsimp at hz hy
  have hp' : p.1.1 ^ 2 + p.1.2 ^ 2 < 2 := hp
  apply h0
  refine ⟨by linarith, ?_⟩
  rcases hy with hle | ⟨h1, h3⟩
  · right; refine ⟨by linarith, ?_⟩
    have hsq : p.1.1 ^ 2 < 2 := by nlinarith
    nlinarith
  · left; linarith

lemma R3piHomeo_mem_U2 {p : P3} (hp : p ∈ Uin) (h1 : p ∈ P3U 1) : R3piHomeo p ∈ P3U 2 := by
  change 1 < (R3piHomeo p).1.1 ∧ (R3piHomeo p).1.1 < 3
  rw [R3piHomeo_Uin_eq hp]; dsimp
  dsimp [P3U] at h1
  have hp' : p.1.1 ^ 2 + p.1.2 ^ 2 < 2 := hp
  have hsq : p.1.1 ^ 2 < 2 := by nlinarith
  constructor <;> nlinarith

lemma R3piHomeo_mem_U1 {p : P3} (hp : p ∈ Uin) (h2 : p ∈ P3U 2) : R3piHomeo p ∈ P3U 1 := by
  change (R3piHomeo p).1.1 < -1
  rw [R3piHomeo_Uin_eq hp]; dsimp
  dsimp [P3U] at h2
  linarith

open Classical in
noncomputable def liftInRaw (a : P3Cocycle.Raw) : P3Cov :=
  if h : a.2.1.1 ∈ Uin then
    match a with
    | ⟨0, y, c⟩ => P3Cocycle.mkPt 0 ⟨R3piHomeo y.1, R3piHomeo_mem_U0 h y.2⟩ (tau1 c)
    | ⟨1, y, c⟩ => P3Cocycle.mkPt 2 ⟨R3piHomeo y.1, R3piHomeo_mem_U2 h y.2⟩ (omega c)
    | ⟨2, y, c⟩ => P3Cocycle.mkPt 1 ⟨R3piHomeo y.1, R3piHomeo_mem_U1 h y.2⟩ (omegaInv c)
  else @Quotient.mk _ P3Cocycle.setoid a

lemma liftInRaw_wd (a b : P3Cocycle.Raw) (hab : P3Cocycle.rel a b) :
    liftInRaw a = liftInRaw b := by
  rcases a with ⟨i, y₁, c₁⟩
  rcases b with ⟨j, y₂, c₂⟩
  have hy : y₁.1 = y₂.1 := hab.1
  by_cases hin : y₁.1 ∈ Uin
  · have hin2 : y₂.1 ∈ Uin := hy ▸ hin
    unfold liftInRaw
    rw [dif_pos hin, dif_pos hin2]
    have hneg := R3piHomeo_Uin_eq hin
    have hrel_c : c₂ = P3g j i y₁.1 c₁ := hab.2
    have hneg_z : (R3piHomeo y₁.1).1.2 = -y₁.1.1.2 := by rw [hneg]
    fin_cases i <;> fin_cases j
    · -- 0, 0
      have hc : c₂ = c₁ := by simpa [P3g] using hrel_c
      subst hc
      apply Quotient.sound
      exact ⟨congr_arg R3piHomeo hy, by simp [P3Cocycle, P3g]⟩
    · -- 0, 1
      have hz : y₁.1.1.2 ≠ 0 := fun h0 ↦ y₁.2 ⟨h0, Or.inl (le_of_lt (hy ▸ y₂.2))⟩
      apply Quotient.sound
      refine ⟨congr_arg R3piHomeo hy, ?_⟩
      change omega c₂ = P3g 2 0 (R3piHomeo y₁.1) (tau1 c₁)
      rw [hrel_c]
      change omega (P3g 1 0 y₁.1 c₁) = P3g 2 0 (R3piHomeo y₁.1) (tau1 c₁)
      simp only [P3g, hneg_z]
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hpos : 0 < -y₁.1.1.2 := by linarith
        rw [if_neg (not_lt.mpr hlt.le), if_pos hpos]
        change (omega * tau0) c₁ = tau1 c₁
        have : omega * tau0 = tau1 := by decide
        rw [this]
      · have hneg' : ¬ 0 < -y₁.1.1.2 := by linarith
        rw [if_pos hgt, if_neg hneg']
        rfl
    · -- 0, 2
      have hz : y₁.1.1.2 ≠ 0 := fun h0 ↦ y₁.2 ⟨h0, Or.inr ⟨le_of_lt (hy ▸ y₂.2).1, le_of_lt (hy ▸ y₂.2).2⟩⟩
      apply Quotient.sound
      refine ⟨congr_arg R3piHomeo hy, ?_⟩
      change omegaInv c₂ = P3g 1 0 (R3piHomeo y₁.1) (tau1 c₁)
      rw [hrel_c]
      change omegaInv (P3g 2 0 y₁.1 c₁) = P3g 1 0 (R3piHomeo y₁.1) (tau1 c₁)
      simp only [P3g, hneg_z]
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hpos : 0 < -y₁.1.1.2 := by linarith
        rw [if_neg (not_lt.mpr hlt.le), if_pos hpos]
        change (omegaInv * tau2) c₁ = tau1 c₁
        have : omegaInv * tau2 = tau1 := by decide
        rw [this]
      · have hneg' : ¬ 0 < -y₁.1.1.2 := by linarith
        rw [if_pos hgt, if_neg hneg']
        rfl
    · -- 1, 0
      have hz : y₁.1.1.2 ≠ 0 := fun h0 ↦ (hy ▸ y₂.2) ⟨h0, Or.inl (le_of_lt y₁.2)⟩
      apply Quotient.sound
      refine ⟨congr_arg R3piHomeo hy, ?_⟩
      change tau1 c₂ = P3g 0 2 (R3piHomeo y₁.1) (omega c₁)
      rw [hrel_c]
      change tau1 (P3g 0 1 y₁.1 c₁) = P3g 0 2 (R3piHomeo y₁.1) (omega c₁)
      simp only [P3g, hneg_z]
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hpos : 0 < -y₁.1.1.2 := by linarith
        rw [if_neg (not_lt.mpr hlt.le), if_pos hpos]
        change (tau1 * tau0) c₁ = omega c₁
        have : tau1 * tau0 = omega := by decide
        rw [this]
      · have hneg' : ¬ 0 < -y₁.1.1.2 := by linarith
        rw [if_pos hgt, if_neg hneg']
        change tau1 c₁ = (tau2 * omega) c₁
        have : tau2 * omega = tau1 := by decide
        rw [this]
    · -- 1, 1
      have hc : c₂ = c₁ := by simpa [P3g] using hrel_c
      subst hc
      apply Quotient.sound
      exact ⟨congr_arg R3piHomeo hy, by simp [P3Cocycle, P3g]⟩
    · -- 1, 2: impossible
      exfalso; have h1 := y₁.2; have h2 := hy ▸ y₂.2; dsimp [P3Cocycle, P3U] at h1 h2; linarith
    · -- 2, 0
      have hz : y₁.1.1.2 ≠ 0 := fun h0 ↦ (hy ▸ y₂.2) ⟨h0, Or.inr ⟨le_of_lt y₁.2.1, le_of_lt y₁.2.2⟩⟩
      apply Quotient.sound
      refine ⟨congr_arg R3piHomeo hy, ?_⟩
      change tau1 c₂ = P3g 0 1 (R3piHomeo y₁.1) (omegaInv c₁)
      rw [hrel_c]
      change tau1 (P3g 0 2 y₁.1 c₁) = P3g 0 1 (R3piHomeo y₁.1) (omegaInv c₁)
      simp only [P3g, hneg_z]
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hpos : 0 < -y₁.1.1.2 := by linarith
        rw [if_neg (not_lt.mpr hlt.le), if_pos hpos]
        change (tau1 * tau2) c₁ = omegaInv c₁
        have : tau1 * tau2 = omegaInv := by decide
        rw [this]
      · have hneg' : ¬ 0 < -y₁.1.1.2 := by linarith
        rw [if_pos hgt, if_neg hneg']
        change tau1 c₁ = (tau0 * omegaInv) c₁
        have : tau0 * omegaInv = tau1 := by decide
        rw [this]
    · -- 2, 1: impossible
      exfalso; have h1 := y₁.2; have h2 := hy ▸ y₂.2; dsimp [P3Cocycle, P3U] at h1 h2; linarith
    · -- 2, 2
      have hc : c₂ = c₁ := by simpa [P3g] using hrel_c
      subst hc
      apply Quotient.sound
      exact ⟨congr_arg R3piHomeo hy, by simp [P3Cocycle, P3g]⟩
  · have hin2 : y₂.1 ∉ Uin := hy ▸ hin
    unfold liftInRaw
    rw [dif_neg hin, dif_neg hin2]
    exact Quotient.sound hab

noncomputable def liftIn : P3Cov → P3Cov :=
  Quotient.lift liftInRaw liftInRaw_wd

lemma liftIn_mkPt_0 {y : {p : P3 // p ∈ P3Cocycle.U 0}} (hy : y.1 ∈ Uin) (c : Fin 3) :
    liftIn (P3Cocycle.mkPt 0 y c) = P3Cocycle.mkPt 0 ⟨R3piHomeo y.1, R3piHomeo_mem_U0 hy y.2⟩ (tau1 c) := by
  change liftInRaw ⟨0, y, c⟩ = _; unfold liftInRaw; rw [dif_pos hy]

lemma liftIn_mkPt_1 {y : {p : P3 // p ∈ P3Cocycle.U 1}} (hy : y.1 ∈ Uin) (c : Fin 3) :
    liftIn (P3Cocycle.mkPt 1 y c) = P3Cocycle.mkPt 2 ⟨R3piHomeo y.1, R3piHomeo_mem_U2 hy y.2⟩ (omega c) := by
  change liftInRaw ⟨1, y, c⟩ = _; unfold liftInRaw; rw [dif_pos hy]

lemma liftIn_mkPt_2 {y : {p : P3 // p ∈ P3Cocycle.U 2}} (hy : y.1 ∈ Uin) (c : Fin 3) :
    liftIn (P3Cocycle.mkPt 2 y c) = P3Cocycle.mkPt 1 ⟨R3piHomeo y.1, R3piHomeo_mem_U1 hy y.2⟩ (omegaInv c) := by
  change liftInRaw ⟨2, y, c⟩ = _; unfold liftInRaw; rw [dif_pos hy]

lemma pi3_liftIn {e : P3Cov} (he : pi3 e ∈ Uin) : pi3 (liftIn e) = R3piHomeo (pi3 e) := by
  obtain ⟨⟨i, y, c⟩, rfl⟩ := Quotient.exists_rep e
  have hy : y.1 ∈ Uin := he
  fin_cases i
  · exact congr_arg pi3 (liftIn_mkPt_0 hy c)
  · exact congr_arg pi3 (liftIn_mkPt_1 hy c)
  · exact congr_arg pi3 (liftIn_mkPt_2 hy c)

lemma liftIn_invol {e : P3Cov} (he : pi3 e ∈ Uin) : liftIn (liftIn e) = e := by
  obtain ⟨⟨i, y, c⟩, rfl⟩ := Quotient.exists_rep e
  have hy : y.1 ∈ Uin := he
  have hy' : R3piHomeo y.1 ∈ Uin := by
    change (R3piHomeo y.1).1.1 ^ 2 + (R3piHomeo y.1).1.2 ^ 2 < 2
    rw [R3piHomeo_Uin_eq hy]; dsimp
    have hsq : y.1.1.1 ^ 2 + y.1.1.2 ^ 2 < 2 := hy
    nlinarith
  have hrr : R3piHomeo (R3piHomeo y.1) = y.1 := by
    apply Subtype.ext
    rw [R3piHomeo_Uin_eq hy', R3piHomeo_Uin_eq hy]; ext <;> dsimp <;> ring
  fin_cases i
  · change liftIn (liftIn (P3Cocycle.mkPt 0 y c)) = P3Cocycle.mkPt 0 y c
    rw [liftIn_mkPt_0 hy c, liftIn_mkPt_0 hy' (tau1 c)]
    apply Quotient.sound
    refine ⟨hrr, ?_⟩
    simp only [P3Cocycle, P3g, Equiv.Perm.coe_one, id_eq]
    change c = (tau1 * tau1) c
    rw [tau1_mul_tau1]; rfl
  · change liftIn (liftIn (P3Cocycle.mkPt 1 y c)) = P3Cocycle.mkPt 1 y c
    rw [liftIn_mkPt_1 hy c, liftIn_mkPt_2 hy' (omega c)]
    apply Quotient.sound
    refine ⟨hrr, ?_⟩
    simp only [P3Cocycle, P3g, Equiv.Perm.coe_one, id_eq]
    change c = (omegaInv * omega) c
    rw [omegaInv_mul_omega]; rfl
  · change liftIn (liftIn (P3Cocycle.mkPt 2 y c)) = P3Cocycle.mkPt 2 y c
    rw [liftIn_mkPt_2 hy c, liftIn_mkPt_1 hy' (omegaInv c)]
    apply Quotient.sound
    refine ⟨hrr, ?_⟩
    simp only [P3Cocycle, P3g, Equiv.Perm.coe_one, id_eq]
    change c = (omega * omegaInv) c
    rw [omega_mul_omegaInv]; rfl

lemma continuousOn_liftIn : ContinuousOn liftIn (pi3 ⁻¹' Uin) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨e, he⟩
  obtain ⟨⟨i, y, c⟩, rfl⟩ := Quotient.exists_rep e
  have hy_in : y.1 ∈ Uin := he
  let O : Set (pi3 ⁻¹' Uin) := {x | pi3 x.1 ∈ P3Cocycle.U i}
  have hO_open : IsOpen O := ((P3Cocycle.isOpen_U i).preimage P3Cocycle.continuous_proj).preimage continuous_subtype_val
  have heO : (⟨P3Cocycle.mkPt i y c, hy_in⟩ : pi3 ⁻¹' Uin) ∈ O := y.2
  let toChart : O → {p : P3 // p ∈ P3Cocycle.U i} × Fin 3 :=
    fun x ↦ (P3Cocycle.trivInv i).symm ⟨x.1.1, x.2⟩
  have htoChart_cont : Continuous toChart :=
    (P3Cocycle.trivInv i).symm.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
  have htoChart_back : ∀ x : O, P3Cocycle.mkPt i (toChart x).1 (toChart x).2 = x.1.1 := fun x ↦
    congr_arg Subtype.val ((P3Cocycle.trivInv i).apply_symm_apply ⟨x.1.1, x.2⟩)
  have htoChart_in : ∀ x : O, (toChart x).1.1 ∈ Uin := fun x ↦ by
    have h := congr_arg P3Cocycle.proj (htoChart_back x)
    rw [P3Cocycle.proj_mkPt] at h
    rw [h]; exact x.1.2
  have hcont_O : Continuous (fun x : O ↦ liftIn x.1.1) := by
    fin_cases i
    · have hf : (fun x : O ↦ liftIn x.1.1) = fun x : O ↦
          P3Cocycle.mkPt 0 ⟨R3piHomeo (toChart x).1.1, R3piHomeo_mem_U0 (htoChart_in x) (toChart x).1.2⟩ (tau1 (toChart x).2) := by
        funext x; rw [← htoChart_back x]; exact liftIn_mkPt_0 (htoChart_in x) (toChart x).2
      rw [hf]
      exact (P3Cocycle.continuous_mkPt 0).comp
        ((Continuous.subtype_mk (R3piHomeo.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp htoChart_cont))) _).prodMk
          (continuous_of_discreteTopology.comp (continuous_snd.comp htoChart_cont)))
    · have hf : (fun x : O ↦ liftIn x.1.1) = fun x : O ↦
          P3Cocycle.mkPt 2 ⟨R3piHomeo (toChart x).1.1, R3piHomeo_mem_U2 (htoChart_in x) (toChart x).1.2⟩ (omega (toChart x).2) := by
        funext x; rw [← htoChart_back x]; exact liftIn_mkPt_1 (htoChart_in x) (toChart x).2
      rw [hf]
      exact (P3Cocycle.continuous_mkPt 2).comp
        ((Continuous.subtype_mk (R3piHomeo.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp htoChart_cont))) _).prodMk
          (continuous_of_discreteTopology.comp (continuous_snd.comp htoChart_cont)))
    · have hf : (fun x : O ↦ liftIn x.1.1) = fun x : O ↦
          P3Cocycle.mkPt 1 ⟨R3piHomeo (toChart x).1.1, R3piHomeo_mem_U1 (htoChart_in x) (toChart x).1.2⟩ (omegaInv (toChart x).2) := by
        funext x; rw [← htoChart_back x]; exact liftIn_mkPt_2 (htoChart_in x) (toChart x).2
      rw [hf]
      exact (P3Cocycle.continuous_mkPt 1).comp
        ((Continuous.subtype_mk (R3piHomeo.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp htoChart_cont))) _).prodMk
          (continuous_of_discreteTopology.comp (continuous_snd.comp htoChart_cont)))
  have hcontOn : ContinuousOn (fun x : pi3 ⁻¹' Uin ↦ liftIn x.1) O :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_O
  exact hcontOn.continuousAt (hO_open.mem_nhds heO)

-- 5b. Annulus homotopy lift on U_ann = {3/2 < r² < 5}
lemma Rtwist_mem_inP3_of_Uann (s : ℝ) {p : P3} (hp : p ∈ Uann) :
    inP3 (Rtwist (s * (3 * Real.pi)) p.1) := by
  have hnorm := Rtwist_norm_sq (s * (3 * Real.pi)) p.1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hnorm; norm_num at hnorm; linarith [hp.1]
  · rw [h] at hnorm; norm_num at hnorm; linarith [hp.1]
  · rw [h] at hnorm; norm_num at hnorm; linarith [hp.2]

noncomputable def annHomotopy : C(I × (pi3 ⁻¹' Uann), P3) where
  toFun se := ⟨Rtwist ((se.1 : ℝ) * (3 * Real.pi)) (pi3 se.2.1).1,
    Rtwist_mem_inP3_of_Uann se.1 se.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_Rtwist.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
      (continuous_subtype_val.comp (P3Cocycle.continuous_proj.comp (continuous_subtype_val.comp continuous_snd))))) _

lemma annHomotopy_zero (e : pi3 ⁻¹' Uann) : annHomotopy (0, e) = pi3 e.1 := by
  apply Subtype.ext
  change Rtwist ((0 : ℝ) * (3 * Real.pi)) (pi3 e.1).1 = (pi3 e.1).1
  rw [zero_mul, Rtwist_zero]

noncomputable def liftAnnHomotopy : C(I × (pi3 ⁻¹' Uann), P3Cov) :=
  cov3.liftHomotopy annHomotopy ⟨Subtype.val, continuous_subtype_val⟩ annHomotopy_zero

noncomputable def liftAnn (e : pi3 ⁻¹' Uann) : P3Cov :=
  liftAnnHomotopy (1, e)

lemma continuous_liftAnn : Continuous liftAnn :=
  liftAnnHomotopy.continuous.comp (continuous_const.prodMk continuous_id)

lemma pi3_liftAnn (e : pi3 ⁻¹' Uann) : pi3 (liftAnn e) = R3piHomeo (pi3 e.1) := by
  have h := congr_fun (cov3.liftHomotopy_lifts annHomotopy ⟨Subtype.val, continuous_subtype_val⟩ annHomotopy_zero) (1, e)
  change pi3 (liftAnn e) = annHomotopy (1, e) at h
  rw [h]
  apply Subtype.ext
  change Rtwist ((1 : ℝ) * (3 * Real.pi)) (pi3 e.1).1 = Rtwist (3 * Real.pi) (pi3 e.1).1
  rw [one_mul]

-- Agreement of liftAnn with id on Uann ∩ Uout (4 < r² < 5)
lemma liftAnn_eq_id_of_Uout (e : pi3 ⁻¹' Uann) (hout : pi3 e.1 ∈ Uout) :
    liftAnn e = e.1 := by
  have hconst : ∀ s : I, annHomotopy (s, e) = pi3 e.1 := by
    intro s
    apply Subtype.ext
    change Rtwist ((s : ℝ) * (3 * Real.pi)) (pi3 e.1).1 = (pi3 e.1).1
    exact Rtwist_of_four_le (le_of_lt hout)
  have hpath : (fun s : I ↦ liftAnnHomotopy (s, e)) = fun _ ↦ e.1 := by
    apply cov3.eq_of_comp_eq (liftAnnHomotopy.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const _ (0 : I)
    · exact cov3.liftHomotopy_zero annHomotopy ⟨Subtype.val, continuous_subtype_val⟩ annHomotopy_zero e
    · funext s
      have hl := congr_fun (cov3.liftHomotopy_lifts annHomotopy ⟨Subtype.val, continuous_subtype_val⟩ annHomotopy_zero) (s, e)
      exact hl.trans (hconst s)
  exact congr_fun hpath 1

-- Explicit 7-piece lifted path at basepoint p_* = (0, √(7/4)) proving liftAnn = liftIn at (0, √(7/4))
noncomputable def rStar : ℝ := Real.sqrt (7 / 4)

lemma rStar_sq : rStar ^ 2 = 7 / 4 := Real.sq_sqrt (by norm_num)
lemma rStar_pos : 0 < rStar := Real.sqrt_pos.mpr (by norm_num)

lemma rStar_cos_pi_div_six : 1 < rStar * (Real.sqrt 3 / 2) := by
  have h1 : 0 < rStar * (Real.sqrt 3 / 2) :=
    mul_pos rStar_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos)
  have hsq : (rStar * (Real.sqrt 3 / 2)) ^ 2 = 21 / 16 := by
    rw [mul_pow, rStar_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith

lemma rStar_lt_three : rStar < 3 := by
  have h := rStar_sq
  nlinarith [rStar_pos]

noncomputable def pStar : P3 :=
  ⟨(0, rStar), ⟨fun h ↦ by linarith [congr_arg Prod.fst h],
    fun h ↦ by linarith [congr_arg Prod.fst h],
    fun h ↦ by linarith [congr_arg Prod.fst h]⟩⟩

lemma pStar_mem_Uann : pStar ∈ Uann := by
  show (3 / 2 : ℝ) < 0 ^ 2 + rStar ^ 2 ∧ 0 ^ 2 + rStar ^ 2 < 5
  rw [rStar_sq]; norm_num

lemma pStar_mem_Uin : pStar ∈ Uin := by
  show 0 ^ 2 + rStar ^ 2 < 2
  rw [rStar_sq]; norm_num

lemma pStar_mem_U0 : pStar ∈ P3U 0 := by
  rintro ⟨hz, _⟩
  exact rStar_pos.ne' hz

-- Base path α_*(s) = Rtwist (3π s) pStar = (-rStar * sin(3π s), rStar * cos(3π s))
lemma annPath_pStar_eq (s : ℝ) :
    Rtwist (s * (3 * Real.pi)) pStar.1 = (-rStar * Real.sin (3 * Real.pi * s), rStar * Real.cos (3 * Real.pi * s)) := by
  rw [Rtwist_of_le_two (by show 0 ^ 2 + rStar ^ 2 ≤ 2; rw [rStar_sq]; norm_num)]
  unfold rot2 pStar; dsimp
  refine Prod.ext (by ring_nf) (by ring_nf)

-- Helper: prove liftAnn e = liftIn e for e = mkPt 0 pStar c (all c : Fin 3)
lemma liftAnn_pStar_eq_liftIn (c : Fin 3) :
    liftAnn ⟨P3Cocycle.mkPt 0 ⟨pStar, pStar_mem_U0⟩ c, pStar_mem_Uann⟩ =
      liftIn (P3Cocycle.mkPt 0 ⟨pStar, pStar_mem_U0⟩ c) := by
  let e0 : pi3 ⁻¹' Uann := ⟨P3Cocycle.mkPt 0 ⟨pStar, pStar_mem_U0⟩ c, pStar_mem_Uann⟩
  let q : I → P3 := fun s ↦ annHomotopy (s, e0)
  have hq_cont : Continuous q := annHomotopy.continuous.comp (continuous_id.prodMk continuous_const)
  have hq_val : ∀ s : I, (q s).1 = (-rStar * Real.sin (3 * Real.pi * (s : ℝ)),
      rStar * Real.cos (3 * Real.pi * (s : ℝ))) := fun s ↦ annPath_pStar_eq s
  -- Bounds on each of the 7 intervals of s ∈ [0, 1]
  have hz_pos_1 : ∀ s : I, (s : ℝ) ≤ 2 / 18 → 0 < (q s).1.2 := by
    intro s hs; rw [hq_val]; dsimp
    have hcos : 0 < Real.cos (3 * Real.pi * (s : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [s.2.1, Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    exact mul_pos rStar_pos hcos
  have hy_lt_neg1_2 : ∀ s : I, 2 / 18 ≤ (s : ℝ) → (s : ℝ) ≤ 4 / 18 → (q s).1.1 < -1 := by
    intro s hs1 hs2; rw [hq_val]; dsimp
    have hsin : Real.sqrt 3 / 2 ≤ Real.sin (3 * Real.pi * (s : ℝ)) := by
      have ha1 : Real.pi / 3 ≤ 3 * Real.pi * (s : ℝ) := by nlinarith [Real.pi_pos]
      have ha2 : 3 * Real.pi * (s : ℝ) ≤ 2 * Real.pi / 3 := by nlinarith [Real.pi_pos]
      rcases le_or_gt (3 * Real.pi * (s : ℝ)) (Real.pi / 2) with hmid | hmid
      · rw [← Real.sin_pi_div_three]
        exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hmid⟩ ha1
      · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_three]
        exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    nlinarith [rStar_cos_pi_div_six, rStar_pos]
  have hz_neg_3 : ∀ s : I, 4 / 18 ≤ (s : ℝ) → (s : ℝ) ≤ 8 / 18 → (q s).1.2 < 0 := by
    intro s hs1 hs2; rw [hq_val]; dsimp
    have hcos : Real.cos (3 * Real.pi * (s : ℝ)) < 0 := by
      have : Real.cos (3 * Real.pi * (s : ℝ)) = -Real.cos (3 * Real.pi * (s : ℝ) - Real.pi) := by
        rw [Real.cos_sub_pi, neg_neg]
      rw [this, neg_lt_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    nlinarith [rStar_pos]
  have hy_in_13_4 : ∀ s : I, 8 / 18 ≤ (s : ℝ) → (s : ℝ) ≤ 10 / 18 → 1 < (q s).1.1 ∧ (q s).1.1 < 3 := by
    intro s hs1 hs2; rw [hq_val]; dsimp
    constructor
    · have hsin : Real.sqrt 3 / 2 ≤ -Real.sin (3 * Real.pi * (s : ℝ)) := by
        have h1 : -Real.sin (3 * Real.pi * (s : ℝ)) = Real.sin (3 * Real.pi * (s : ℝ) - Real.pi) := by
          rw [Real.sin_sub_pi]
        rw [h1]
        have ha1 : Real.pi / 3 ≤ 3 * Real.pi * (s : ℝ) - Real.pi := by nlinarith [Real.pi_pos]
        have ha2 : 3 * Real.pi * (s : ℝ) - Real.pi ≤ 2 * Real.pi / 3 := by nlinarith [Real.pi_pos]
        rcases le_or_gt (3 * Real.pi * (s : ℝ) - Real.pi) (Real.pi / 2) with hmid | hmid
        · rw [← Real.sin_pi_div_three]
          exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], hmid⟩ ha1
        · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_three]
          exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
      nlinarith [rStar_cos_pi_div_six, rStar_pos]
    · have := Real.neg_one_le_sin (3 * Real.pi * (s : ℝ))
      nlinarith [rStar_lt_three, rStar_pos]
  have hz_pos_5 : ∀ s : I, 10 / 18 ≤ (s : ℝ) → (s : ℝ) ≤ 14 / 18 → 0 < (q s).1.2 := by
    intro s hs1 hs2; rw [hq_val]; dsimp
    have hcos : 0 < Real.cos (3 * Real.pi * (s : ℝ)) := by
      have : Real.cos (3 * Real.pi * (s : ℝ)) = Real.cos (3 * Real.pi * (s : ℝ) - 2 * Real.pi) := by
        rw [Real.cos_sub_two_pi]
      rw [this]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    exact mul_pos rStar_pos hcos
  have hy_lt_neg1_6 : ∀ s : I, 14 / 18 ≤ (s : ℝ) → (s : ℝ) ≤ 16 / 18 → (q s).1.1 < -1 := by
    intro s hs1 hs2; rw [hq_val]; dsimp
    have hsin : Real.sqrt 3 / 2 ≤ Real.sin (3 * Real.pi * (s : ℝ)) := by
      have h1 : Real.sin (3 * Real.pi * (s : ℝ)) = Real.sin (3 * Real.pi * (s : ℝ) - 2 * Real.pi) := by
        rw [Real.sin_sub_two_pi]
      rw [h1]
      have ha1 : Real.pi / 3 ≤ 3 * Real.pi * (s : ℝ) - 2 * Real.pi := by nlinarith [Real.pi_pos]
      have ha2 : 3 * Real.pi * (s : ℝ) - 2 * Real.pi ≤ 2 * Real.pi / 3 := by nlinarith [Real.pi_pos]
      rcases le_or_gt (3 * Real.pi * (s : ℝ) - 2 * Real.pi) (Real.pi / 2) with hmid | hmid
      · rw [← Real.sin_pi_div_three]
        exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hmid⟩ ha1
      · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_three]
        exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    nlinarith [rStar_cos_pi_div_six, rStar_pos]
  have hz_neg_7 : ∀ s : I, 16 / 18 ≤ (s : ℝ) → (q s).1.2 < 0 := by
    intro s hs1; rw [hq_val]; dsimp
    have hcos : Real.cos (3 * Real.pi * (s : ℝ)) < 0 := by
      have : Real.cos (3 * Real.pi * (s : ℝ)) = -Real.cos (3 * Real.pi * (s : ℝ) - 3 * Real.pi) := by
        have h3 : 3 * Real.pi * (s : ℝ) = (3 * Real.pi * (s : ℝ) - 3 * Real.pi) + Real.pi + 2 * Real.pi := by ring
        conv_lhs => rw [h3]
        rw [Real.cos_add_two_pi, Real.cos_add_pi]
      rw [this, neg_lt_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [s.2.2, Real.pi_pos]⟩
    nlinarith [rStar_pos]
  -- Define the explicit 7-piece continuous lifted path Γ : I → P3Cov
  let Γ : I → P3Cov := fun s ↦
    if h1 : (s : ℝ) ≤ 2 / 18 then P3Cocycle.mkPt 0 ⟨q s, fun ⟨hz, _⟩ ↦ (hz_pos_1 s h1).ne' hz⟩ c
    else if h2 : (s : ℝ) ≤ 4 / 18 then P3Cocycle.mkPt 1 ⟨q s, hy_lt_neg1_2 s (by linarith) h2⟩ c
    else if h3 : (s : ℝ) ≤ 8 / 18 then P3Cocycle.mkPt 0 ⟨q s, fun ⟨hz, _⟩ ↦ (hz_neg_3 s (by linarith) h3).ne hz⟩ (tau0 c)
    else if h4 : (s : ℝ) ≤ 10 / 18 then P3Cocycle.mkPt 2 ⟨q s, hy_in_13_4 s (by linarith) h4⟩ ((tau2 * tau0) c)
    else if h5 : (s : ℝ) ≤ 14 / 18 then P3Cocycle.mkPt 0 ⟨q s, fun ⟨hz, _⟩ ↦ (hz_pos_5 s (by linarith) h5).ne' hz⟩ ((tau2 * tau0) c)
    else if h6 : (s : ℝ) ≤ 16 / 18 then P3Cocycle.mkPt 1 ⟨q s, hy_lt_neg1_6 s (by linarith) h6⟩ ((tau2 * tau0) c)
    else P3Cocycle.mkPt 0 ⟨q s, fun ⟨hz, _⟩ ↦ (hz_neg_7 s (by linarith)).ne hz⟩ (tau1 c)
  have hΓ_proj : pi3 ∘ Γ = q := by
    funext s; change pi3 (Γ s) = q s; dsimp [Γ]; split_ifs <;> rfl
  have hΓ_zero : Γ 0 = e0.1 := by
    dsimp [Γ]
    rw [dif_pos (by norm_num : (0 : ℝ) ≤ 2 / 18)]
    apply Quotient.sound
    refine ⟨annHomotopy_zero e0, ?_⟩
    simp [P3Cocycle, P3g]
  -- Check continuity of Γ via agreement on the 7 closed pieces covering I
  have hΓ_cont : Continuous Γ := by
    -- Helper to glue on [a, b]
    have hcont_on : ∀ (S : Set I) (i : Fin 3) (c' : Fin 3)
        (hmem : ∀ s ∈ S, q s ∈ P3Cocycle.U i)
        (_heq : ∀ s (hs : s ∈ S), Γ s = P3Cocycle.mkPt i ⟨q s, hmem s hs⟩ c'),
        ContinuousOn Γ S := by
      intro S i c' hmem heq
      have h1 : Continuous (fun s : S ↦ P3Cocycle.mkPt i ⟨q s.1, hmem s.1 s.2⟩ c') :=
        (P3Cocycle.continuous_mkPt i).comp
          ((Continuous.subtype_mk (hq_cont.comp continuous_subtype_val) _).prodMk continuous_const)
      rw [continuousOn_iff_continuous_domRestrict]
      exact h1.congr fun s ↦ (heq s.1 s.2).symm
    have h1 : ContinuousOn Γ {s : I | (s : ℝ) ≤ 2 / 18} :=
      hcont_on _ 0 c (fun s hs ⟨hz, _⟩ ↦ (hz_pos_1 s hs).ne' hz)
        (fun s hs ↦ by dsimp [Γ]; rw [dif_pos (show (s : ℝ) ≤ 2 / 18 from hs)])
    have h2 : ContinuousOn Γ {s : I | 2 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 4 / 18} :=
      hcont_on _ 1 c (fun s hs ↦ hy_lt_neg1_2 s hs.1 hs.2) fun s hs ↦ by
        dsimp [Γ]
        by_cases h1' : (s : ℝ) ≤ 2 / 18
        · rw [dif_pos h1']; apply Quotient.sound; refine ⟨rfl, ?_⟩
          simp [P3Cocycle, P3g, hz_pos_1 s h1']
        · rw [dif_neg h1', dif_pos hs.2]
    have h3 : ContinuousOn Γ {s : I | 4 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 8 / 18} :=
      hcont_on _ 0 (tau0 c) (fun s hs ⟨hz, _⟩ ↦ (hz_neg_3 s hs.1 hs.2).ne hz) fun s hs ↦ by
        dsimp [Γ]
        rw [dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 2 / 18)]
        by_cases h2' : (s : ℝ) ≤ 4 / 18
        · rw [dif_pos h2']; apply Quotient.sound; refine ⟨rfl, ?_⟩
          simp [P3Cocycle, P3g, not_lt.mpr (hz_neg_3 s hs.1 hs.2).le]
        · rw [dif_neg h2', dif_pos hs.2]
    have h4 : ContinuousOn Γ {s : I | 8 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 10 / 18} :=
      hcont_on _ 2 ((tau2 * tau0) c) (fun s hs ↦ hy_in_13_4 s hs.1 hs.2) fun s hs ↦ by
        dsimp [Γ]
        rw [dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 2 / 18),
          dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 4 / 18)]
        by_cases h3' : (s : ℝ) ≤ 8 / 18
        · rw [dif_pos h3']; apply Quotient.sound; refine ⟨rfl, ?_⟩
          simp [P3Cocycle, P3g, not_lt.mpr (hz_neg_3 s (by linarith [hs.1]) h3').le]
        · rw [dif_neg h3', dif_pos hs.2]
    have h5 : ContinuousOn Γ {s : I | 10 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 14 / 18} :=
      hcont_on _ 0 ((tau2 * tau0) c) (fun s hs ⟨hz, _⟩ ↦ (hz_pos_5 s hs.1 hs.2).ne' hz) fun s hs ↦ by
        dsimp [Γ]
        rw [dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 2 / 18),
          dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 4 / 18),
          dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 8 / 18)]
        by_cases h4' : (s : ℝ) ≤ 10 / 18
        · rw [dif_pos h4']; apply Quotient.sound; refine ⟨rfl, ?_⟩
          simp [P3Cocycle, P3g, hz_pos_5 s hs.1 hs.2]
        · rw [dif_neg h4', dif_pos hs.2]
    have h6 : ContinuousOn Γ {s : I | 14 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 16 / 18} :=
      hcont_on _ 1 ((tau2 * tau0) c) (fun s hs ↦ hy_lt_neg1_6 s hs.1 hs.2) fun s hs ↦ by
        dsimp [Γ]
        rw [dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 2 / 18),
          dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 4 / 18),
          dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 8 / 18),
          dif_neg (by linarith [hs.1] : ¬ (s : ℝ) ≤ 10 / 18)]
        by_cases h5' : (s : ℝ) ≤ 14 / 18
        · rw [dif_pos h5']; apply Quotient.sound; refine ⟨rfl, ?_⟩
          simp [P3Cocycle, P3g, hz_pos_5 s (by linarith [hs.1]) h5']
        · rw [dif_neg h5', dif_pos hs.2]
    have h7 : ContinuousOn Γ {s : I | 16 / 18 ≤ (s : ℝ)} :=
      hcont_on _ 0 (tau1 c) (fun s hs ⟨hz, _⟩ ↦ (hz_neg_7 s hs).ne hz) fun s hs ↦ by
        have hs' : 16 / 18 ≤ (s : ℝ) := hs
        dsimp [Γ]
        rw [dif_neg (by linarith : ¬ (s : ℝ) ≤ 2 / 18),
          dif_neg (by linarith : ¬ (s : ℝ) ≤ 4 / 18),
          dif_neg (by linarith : ¬ (s : ℝ) ≤ 8 / 18),
          dif_neg (by linarith : ¬ (s : ℝ) ≤ 10 / 18),
          dif_neg (by linarith : ¬ (s : ℝ) ≤ 14 / 18)]
        by_cases h6' : (s : ℝ) ≤ 16 / 18
        · rw [dif_pos h6']; apply Quotient.sound; refine ⟨rfl, ?_⟩
          simp [P3Cocycle, P3g, not_lt.mpr (hz_neg_7 s hs').le]
          change tau1 c = (tau0 * (tau2 * tau0)) c
          have : tau0 * (tau2 * tau0) = tau1 := by decide
          rw [this]
        · rw [dif_neg h6']
    -- Combine the 7 closed sets via continuousOn_union_of_isClosed
    have hc1 : IsClosed {s : I | (s : ℝ) ≤ 2 / 18} := isClosed_le continuous_subtype_val continuous_const
    have hc2 : IsClosed {s : I | 2 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 4 / 18} :=
      (isClosed_le continuous_const continuous_subtype_val).inter (isClosed_le continuous_subtype_val continuous_const)
    have hc3 : IsClosed {s : I | 4 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 8 / 18} :=
      (isClosed_le continuous_const continuous_subtype_val).inter (isClosed_le continuous_subtype_val continuous_const)
    have hc4 : IsClosed {s : I | 8 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 10 / 18} :=
      (isClosed_le continuous_const continuous_subtype_val).inter (isClosed_le continuous_subtype_val continuous_const)
    have hc5 : IsClosed {s : I | 10 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 14 / 18} :=
      (isClosed_le continuous_const continuous_subtype_val).inter (isClosed_le continuous_subtype_val continuous_const)
    have hc6 : IsClosed {s : I | 14 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 16 / 18} :=
      (isClosed_le continuous_const continuous_subtype_val).inter (isClosed_le continuous_subtype_val continuous_const)
    have hc7 : IsClosed {s : I | 16 / 18 ≤ (s : ℝ)} := isClosed_le continuous_const continuous_subtype_val
    have hall := (((((h1.union_of_isClosed h2 hc1 hc2).union_of_isClosed h3 (hc1.union hc2) hc3).union_of_isClosed
      h4 ((hc1.union hc2).union hc3) hc4).union_of_isClosed
      h5 (((hc1.union hc2).union hc3).union hc4) hc5).union_of_isClosed
      h6 ((((hc1.union hc2).union hc3).union hc4).union hc5) hc6).union_of_isClosed
      h7 (((((hc1.union hc2).union hc3).union hc4).union hc5).union hc6) hc7
    rw [← continuousOn_univ]
    refine hall.mono fun s _ ↦ ?_
    change (((((((s : ℝ) ≤ 2 / 18 ∨ (2 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 4 / 18)) ∨
      (4 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 8 / 18)) ∨ (8 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 10 / 18)) ∨
      (10 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 14 / 18)) ∨ (14 / 18 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 16 / 18)) ∨
      16 / 18 ≤ (s : ℝ))
    by_cases a1 : (s : ℝ) ≤ 2 / 18
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl a1)))))
    by_cases a2 : (s : ℝ) ≤ 4 / 18
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, a2⟩)))))
    by_cases a3 : (s : ℝ) ≤ 8 / 18
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, a3⟩))))
    by_cases a4 : (s : ℝ) ≤ 10 / 18
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, a4⟩)))
    by_cases a5 : (s : ℝ) ≤ 14 / 18
    · exact Or.inl (Or.inl (Or.inr ⟨by linarith, a5⟩))
    by_cases a6 : (s : ℝ) ≤ 16 / 18
    · exact Or.inl (Or.inr ⟨by linarith, a6⟩)
    exact Or.inr (by linarith)
  -- By uniqueness of path lifting, liftAnnHomotopy (s, e0) = Γ s!
  have heq_path : (fun s : I ↦ liftAnnHomotopy (s, e0)) = Γ := by
    apply cov3.eq_of_comp_eq (liftAnnHomotopy.continuous.comp (continuous_id.prodMk continuous_const))
      hΓ_cont _ (0 : I)
    · rw [hΓ_zero]
      exact cov3.liftHomotopy_zero annHomotopy ⟨Subtype.val, continuous_subtype_val⟩ annHomotopy_zero e0
    · funext s
      have hl := congr_fun (cov3.liftHomotopy_lifts annHomotopy ⟨Subtype.val, continuous_subtype_val⟩ annHomotopy_zero) (s, e0)
      exact hl.trans (congr_fun hΓ_proj s).symm
  have h1 := congr_fun heq_path 1
  change liftAnn e0 = Γ 1 at h1
  rw [h1]
  dsimp [Γ]
  rw [dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 2 / 18),
    dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 4 / 18),
    dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 8 / 18),
    dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 10 / 18),
    dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 14 / 18),
    dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 16 / 18)]
  rw [liftIn_mkPt_0 pStar_mem_Uin c]
  apply Quotient.sound
  refine ⟨?_, by simp [P3Cocycle, P3g]⟩
  apply Subtype.ext
  change Rtwist ((1 : ℝ) * (3 * Real.pi)) pStar.1 = Rtwist (3 * Real.pi) pStar.1
  rw [one_mul]

-- Agreement of liftAnn with liftIn on ALL of Uann ∩ Uin (3/2 < r² < 2)
lemma liftAnn_eq_liftIn_of_Uin (e : pi3 ⁻¹' Uann) (hin : pi3 e.1 ∈ Uin) :
    liftAnn e = liftIn e.1 := by
  -- Connect pi3 e.1 to pStar inside Uann ∩ Uin via radial scaling + circular arc!
  let p0 : ℝ × ℝ := (pi3 e.1).1
  have hr0_sq : (3 / 2 : ℝ) < p0.1 ^ 2 + p0.2 ^ 2 ∧ p0.1 ^ 2 + p0.2 ^ 2 < 2 := ⟨e.2.1, hin⟩
  let r0 : ℝ := Real.sqrt (p0.1 ^ 2 + p0.2 ^ 2)
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (by linarith [hr0_sq.1])
  have hr0_sq_eq : r0 ^ 2 = p0.1 ^ 2 + p0.2 ^ 2 := Real.sq_sqrt (by linarith [hr0_sq.1])
  -- Polar angle φ₀ of p0 via Complex.arg
  let z0 : ℂ := Complex.equivRealProdCLM.symm p0
  have hz0_norm : ‖z0‖ = r0 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    show Real.sqrt (p0.1 * p0.1 + p0.2 * p0.2) = Real.sqrt (p0.1 ^ 2 + p0.2 ^ 2)
    congr 1; ring
  have hp0_polar : p0 = (r0 * Real.cos z0.arg, r0 * Real.sin z0.arg) := by
    have hcos := Complex.cos_arg (x := z0) (by intro h0; rw [h0, norm_zero] at hz0_norm; linarith)
    have hsin := Complex.sin_arg z0
    have hre : z0.re = p0.1 := rfl
    have him : z0.im = p0.2 := rfl
    rw [hz0_norm, hre] at hcos
    rw [hz0_norm, him] at hsin
    refine Prod.ext (by field_simp [hr0_pos.ne'] at hcos; linarith)
      (by field_simp [hr0_pos.ne'] at hsin; linarith)
  -- Path γ_base : I → P3 from pi3 e.1 to pStar staying inside Uann ∩ Uin:
  -- r(t) = (1 - t) * r0 + t * rStar, angle(t) = (1 - t) * z0.arg + t * (π / 2)
  let rFun : I → ℝ := fun t ↦ (1 - (t : ℝ)) * r0 + (t : ℝ) * rStar
  let aFun : I → ℝ := fun t ↦ (1 - (t : ℝ)) * z0.arg + (t : ℝ) * (Real.pi / 2)
  have hrFun_bounds : ∀ t : I, (3 / 2 : ℝ) < (rFun t) ^ 2 ∧ (rFun t) ^ 2 < 2 := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hmin_lt : Real.sqrt (3 / 2) < rFun t := by
      have ha : Real.sqrt (3 / 2) < r0 := Real.sqrt_lt_sqrt (by norm_num) hr0_sq.1
      have hb : Real.sqrt (3 / 2) < rStar := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rcases ht0.eq_or_lt with h0 | h0
      · dsimp [rFun]; rw [← h0]; linarith
      · dsimp [rFun]; nlinarith
    have hmax_lt : rFun t < Real.sqrt 2 := by
      have ha : r0 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) hr0_sq.2
      have hb : rStar < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rcases ht0.eq_or_lt with h0 | h0
      · dsimp [rFun]; rw [← h0]; linarith
      · dsimp [rFun]; nlinarith
    have hrpos : 0 < rFun t := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hmin_lt
    constructor
    · have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (3 / 2 : ℝ)]) hmin_lt
      rwa [Real.sq_sqrt (by norm_num)] at this
    · have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 : ℝ)]) hmax_lt
      rwa [Real.sq_sqrt (by norm_num)] at this
  let γRaw : I → ℝ × ℝ := fun t ↦ (rFun t * Real.cos (aFun t), rFun t * Real.sin (aFun t))
  have hγRaw_norm : ∀ t : I, (γRaw t).1 ^ 2 + (γRaw t).2 ^ 2 = (rFun t) ^ 2 := by
    intro t; dsimp [γRaw]
    have h := Real.sin_sq_add_cos_sq (aFun t)
    nlinarith
  have hγRaw_inP3 : ∀ t : I, inP3 (γRaw t) := by
    intro t
    have hb := hrFun_bounds t
    have hn := hγRaw_norm t
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h] at hn; norm_num at hn; linarith [hb.1]
    · rw [h] at hn; norm_num at hn; linarith [hb.1]
    · rw [h] at hn; norm_num at hn; linarith [hb.2]
  let γ : C(I, P3) :=
    { toFun := fun t ↦ ⟨γRaw t, hγRaw_inP3 t⟩
      continuous_toFun := by
        have hr_c : Continuous rFun :=
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        have ha_c : Continuous aFun :=
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        exact Continuous.subtype_mk
          ((hr_c.mul (Real.continuous_cos.comp ha_c)).prodMk (hr_c.mul (Real.continuous_sin.comp ha_c))) _ }
  have hγ_zero : γ 0 = pi3 e.1 := by
    apply Subtype.ext
    change γRaw 0 = p0
    rw [hp0_polar]
    simp [γRaw, rFun, aFun]
  have hγ_one : γ 1 = pStar := by
    apply Subtype.ext
    change γRaw 1 = (0, rStar)
    simp [γRaw, rFun, aFun, Real.cos_pi_div_two, Real.sin_pi_div_two]
  -- Lift γ starting at e.1!
  let Γ : C(I, P3Cov) := cov3.liftPath γ e.1 hγ_zero
  have hΓ_lifts : ∀ t : I, pi3 (Γ t) = γ t := fun t ↦ congr_fun (cov3.liftPath_lifts γ e.1 hγ_zero) t
  have hΓ_inUann : ∀ t : I, pi3 (Γ t) ∈ Uann := fun t ↦ by
    rw [hΓ_lifts t]; show (3 / 2 : ℝ) < (γRaw t).1 ^ 2 + (γRaw t).2 ^ 2 ∧ (γRaw t).1 ^ 2 + (γRaw t).2 ^ 2 < 5
    rw [hγRaw_norm t]; exact ⟨(hrFun_bounds t).1, by linarith [(hrFun_bounds t).2]⟩
  have hΓ_inUin : ∀ t : I, pi3 (Γ t) ∈ Uin := fun t ↦ by
    rw [hΓ_lifts t]; show (γRaw t).1 ^ 2 + (γRaw t).2 ^ 2 < 2
    rw [hγRaw_norm t]; exact (hrFun_bounds t).2
  -- Compare the two continuous lifts t ↦ liftAnn ⟨Γ t, _⟩ and t ↦ liftIn (Γ t) on I!
  let f1 : I → P3Cov := fun t ↦ liftAnn ⟨Γ t, hΓ_inUann t⟩
  let f2 : I → P3Cov := fun t ↦ liftIn (Γ t)
  have hf1_cont : Continuous f1 :=
    continuous_liftAnn.comp (Continuous.subtype_mk Γ.continuous _)
  have hf2_cont : Continuous f2 :=
    continuousOn_liftIn.comp_continuous Γ.continuous hΓ_inUin
  have hcomp : pi3 ∘ f1 = pi3 ∘ f2 := by
    funext t
    change pi3 (liftAnn ⟨Γ t, hΓ_inUann t⟩) = pi3 (liftIn (Γ t))
    rw [pi3_liftAnn, pi3_liftIn (hΓ_inUin t)]
  -- At t = 1: pi3 (Γ 1) = pStar ∈ P3U 0, so Γ 1 = mkPt 0 pStar c for some c : Fin 3!
  have hΓ1_proj : pi3 (Γ 1) = pStar := (hΓ_lifts 1).trans hγ_one
  have hΓ1_mem : pi3 (Γ 1) ∈ P3Cocycle.U 0 := hΓ1_proj.symm ▸ pStar_mem_U0
  let yc := (P3Cocycle.trivInv 0).symm ⟨Γ 1, hΓ1_mem⟩
  have hΓ1_eq : Γ 1 = P3Cocycle.mkPt 0 ⟨pStar, pStar_mem_U0⟩ yc.2 := by
    have hback := congr_arg Subtype.val ((P3Cocycle.trivInv 0).apply_symm_apply ⟨Γ 1, hΓ1_mem⟩)
    change P3Cocycle.mkPt 0 yc.1 yc.2 = Γ 1 at hback
    rw [← hback]
    have hyc1 : yc.1 = ⟨pStar, pStar_mem_U0⟩ := by
      apply Subtype.ext
      have := congr_arg pi3 hback
      exact this.trans hΓ1_proj
    rw [hyc1]
  have hf12_one : f1 1 = f2 1 := by
    change liftAnn ⟨Γ 1, hΓ_inUann 1⟩ = liftIn (Γ 1)
    have hsub : (⟨Γ 1, hΓ_inUann 1⟩ : pi3 ⁻¹' Uann) = ⟨P3Cocycle.mkPt 0 ⟨pStar, pStar_mem_U0⟩ yc.2, pStar_mem_Uann⟩ :=
      Subtype.ext hΓ1_eq
    rw [hsub, hΓ1_eq]
    exact liftAnn_pStar_eq_liftIn yc.2
  have hf12 : f1 = f2 := cov3.eq_of_comp_eq hf1_cont hf2_cont hcomp 1 hf12_one
  have h0 := congr_fun hf12 0
  have hΓ0 : Γ 0 = e.1 := cov3.liftPath_zero γ e.1 hγ_zero
  change liftAnn ⟨Γ 0, hΓ_inUann 0⟩ = liftIn (Γ 0) at h0
  have hsub0 : (⟨Γ 0, hΓ_inUann 0⟩ : pi3 ⁻¹' Uann) = e := Subtype.ext hΓ0
  rwa [hsub0, hΓ0] at h0

-- 5c. Global liftFwd : P3Cov → P3Cov and Homeomorph R3piLift : P3Cov ≃ₜ P3Cov
open Classical in
noncomputable def liftFwd (e : P3Cov) : P3Cov :=
  if _hin : pi3 e ∈ Uin then liftIn e
  else if hann : pi3 e ∈ Uann then liftAnn ⟨e, hann⟩
  else e

lemma liftFwd_eq_liftIn {e : P3Cov} (he : pi3 e ∈ Uin) : liftFwd e = liftIn e := by
  unfold liftFwd; rw [dif_pos he]

lemma liftFwd_eq_liftAnn {e : P3Cov} (he : pi3 e ∈ Uann) : liftFwd e = liftAnn ⟨e, he⟩ := by
  unfold liftFwd
  by_cases hin : pi3 e ∈ Uin
  · rw [dif_pos hin]; exact (liftAnn_eq_liftIn_of_Uin ⟨e, he⟩ hin).symm
  · rw [dif_neg hin, dif_pos he]

lemma liftFwd_eq_id {e : P3Cov} (he : pi3 e ∈ Uout) : liftFwd e = e := by
  unfold liftFwd
  have hnin : pi3 e ∉ Uin := fun h ↦ by dsimp [Uin, Uout] at h he; linarith
  rw [dif_neg hnin]
  by_cases hann : pi3 e ∈ Uann
  · rw [dif_pos hann]; exact liftAnn_eq_id_of_Uout ⟨e, hann⟩ he
  · rw [dif_neg hann]

lemma continuous_liftFwd : Continuous liftFwd := by
  rw [continuous_iff_continuousAt]
  intro e
  by_cases hin : pi3 e ∈ Uin
  · exact (continuousOn_liftIn.congr fun x hx ↦ liftFwd_eq_liftIn hx).continuousAt
      ((isOpen_Uin.preimage P3Cocycle.continuous_proj).mem_nhds hin)
  · by_cases hann : pi3 e ∈ Uann
    · have hcontOn : ContinuousOn liftFwd (pi3 ⁻¹' Uann) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact continuous_liftAnn.congr fun x ↦ (liftFwd_eq_liftAnn x.2).symm
      exact hcontOn.continuousAt ((isOpen_Uann.preimage P3Cocycle.continuous_proj).mem_nhds hann)
    · have hout : pi3 e ∈ Uout := by
        have h1 : 2 ≤ (pi3 e).1.1 ^ 2 + (pi3 e).1.2 ^ 2 := not_lt.mp hin
        have h2 : ¬ (pi3 e).1.1 ^ 2 + (pi3 e).1.2 ^ 2 < 5 := fun hlt ↦ hann ⟨by linarith, hlt⟩
        have h3 : 5 ≤ (pi3 e).1.1 ^ 2 + (pi3 e).1.2 ^ 2 := not_lt.mp h2
        show (4 : ℝ) < (pi3 e).1.1 ^ 2 + (pi3 e).1.2 ^ 2
        linarith
      have hcontOn : ContinuousOn liftFwd (pi3 ⁻¹' Uout) :=
        continuousOn_id.congr fun x hx ↦ liftFwd_eq_id hx
      exact hcontOn.continuousAt ((isOpen_Uout.preimage P3Cocycle.continuous_proj).mem_nhds hout)

lemma pi3_liftFwd (e : P3Cov) : pi3 (liftFwd e) = R3piHomeo (pi3 e) := by
  by_cases hin : pi3 e ∈ Uin
  · rw [liftFwd_eq_liftIn hin, pi3_liftIn hin]
  · by_cases hann : pi3 e ∈ Uann
    · rw [liftFwd_eq_liftAnn hann, pi3_liftAnn]
    · have hout : pi3 e ∈ Uout := by
        have h1 : 2 ≤ (pi3 e).1.1 ^ 2 + (pi3 e).1.2 ^ 2 := not_lt.mp hin
        have h2 : ¬ (pi3 e).1.1 ^ 2 + (pi3 e).1.2 ^ 2 < 5 := fun hlt ↦ hann ⟨by linarith, hlt⟩
        have h3 : 5 ≤ (pi3 e).1.1 ^ 2 + (pi3 e).1.2 ^ 2 := not_lt.mp h2
        show (4 : ℝ) < (pi3 e).1.1 ^ 2 + (pi3 e).1.2 ^ 2
        linarith
      rw [liftFwd_eq_id hout]
      apply Subtype.ext
      exact (Rtwist_of_four_le (le_of_lt hout)).symm

lemma bijective_liftFwd : Function.Bijective liftFwd := by
  -- Prove injectivity and surjectivity fiberwise!
  have hfib : ∀ x : P3, Function.Bijective (fun e : pi3 ⁻¹' {x} ↦
      (⟨liftFwd e.1, by rw [Set.mem_preimage, Set.mem_singleton_iff, pi3_liftFwd, e.2]⟩ :
        pi3 ⁻¹' {R3piHomeo x})) := by
    intro x
    by_cases hin : x ∈ Uin
    · have hin' : R3piHomeo x ∈ Uin := by
        change (R3piHomeo x).1.1 ^ 2 + (R3piHomeo x).1.2 ^ 2 < 2
        rw [R3piHomeo_Uin_eq hin]; dsimp
        have hx : x.1.1 ^ 2 + x.1.2 ^ 2 < 2 := hin
        nlinarith
      have hrr : R3piHomeo (R3piHomeo x) = x := by
        apply Subtype.ext; rw [R3piHomeo_Uin_eq hin', R3piHomeo_Uin_eq hin]; ext <;> dsimp <;> ring
      refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
      · have ha : pi3 a.1 ∈ Uin := (show pi3 a.1 = x from a.2).symm ▸ hin
        have hb : pi3 b.1 ∈ Uin := (show pi3 b.1 = x from b.2).symm ▸ hin
        have hval : liftIn a.1 = liftIn b.1 := by
          have := congr_arg Subtype.val hab
          change liftFwd a.1 = liftFwd b.1 at this
          rwa [liftFwd_eq_liftIn ha, liftFwd_eq_liftIn hb] at this
        apply Subtype.ext
        rw [← liftIn_invol ha, ← liftIn_invol hb, hval]
      · have hb' : pi3 b.1 ∈ Uin := (show pi3 b.1 = R3piHomeo x from b.2).symm ▸ hin'
        have hliftb_proj : pi3 (liftIn b.1) = x := by
          rw [pi3_liftIn hb', show pi3 b.1 = R3piHomeo x from b.2, hrr]
        refine ⟨⟨liftIn b.1, hliftb_proj⟩, ?_⟩
        apply Subtype.ext
        change liftFwd (liftIn b.1) = b.1
        rw [liftFwd_eq_liftIn (hliftb_proj.symm ▸ hin), liftIn_invol hb']
    · by_cases hann : x ∈ Uann
      · -- On Uann, liftFwd on the fiber is cov3.monodromy along the path s ↦ Rtwist (3π s) x!
        let γx : Path x (R3piHomeo x) :=
          { toFun := fun s ↦ ⟨Rtwist ((s : ℝ) * (3 * Real.pi)) x.1, Rtwist_mem_inP3_of_Uann s hann⟩
            continuous_toFun := Continuous.subtype_mk
              (continuous_Rtwist.comp (((continuous_subtype_val).mul continuous_const).prodMk continuous_const)) _
            source' := Subtype.ext (by change Rtwist ((0 : ℝ) * (3 * Real.pi)) x.1 = x.1; rw [zero_mul, Rtwist_zero])
            target' := Subtype.ext (by change Rtwist ((1 : ℝ) * (3 * Real.pi)) x.1 = Rtwist (3 * Real.pi) x.1; rw [one_mul]) }
        have heq_mono : (fun e : pi3 ⁻¹' {x} ↦
            (⟨liftFwd e.1, by rw [Set.mem_preimage, Set.mem_singleton_iff, pi3_liftFwd, e.2]⟩ :
              pi3 ⁻¹' {R3piHomeo x})) = cov3.monodromy ⟦γx⟧ := by
          funext e; apply Subtype.ext
          have he_ann : pi3 e.1 ∈ Uann := e.2.symm ▸ hann
          change liftFwd e.1 = (cov3.monodromy ⟦γx⟧ e).1
          rw [liftFwd_eq_liftAnn he_ann]
          -- Show liftAnnHomotopy (·, ⟨e.1, he_ann⟩) is the path lift of γx starting at e.1
          let Γ : C(I, P3Cov) := liftAnnHomotopy.comp ((ContinuousMap.id I).prodMk (.const I ⟨e.1, he_ann⟩))
          have hΓ0 : Γ 0 = e.1 := cov3.liftHomotopy_zero annHomotopy ⟨Subtype.val, continuous_subtype_val⟩ annHomotopy_zero ⟨e.1, he_ann⟩
          have hΓlifts : pi3 ∘ Γ = γx := by
            funext s
            change pi3 (Γ s) = γx s
            have hl := congr_fun (cov3.liftHomotopy_lifts annHomotopy ⟨Subtype.val, continuous_subtype_val⟩ annHomotopy_zero) (s, ⟨e.1, he_ann⟩)
            change pi3 (Γ s) = annHomotopy (s, ⟨e.1, he_ann⟩) at hl
            rw [hl]; apply Subtype.ext
            change Rtwist ((s : ℝ) * (3 * Real.pi)) (pi3 e.1).1 = Rtwist ((s : ℝ) * (3 * Real.pi)) x.1
            rw [show pi3 e.1 = x from e.2]
          have hγ0 : (γx : C(I, P3)) 0 = pi3 e.1 := γx.source.trans e.2.symm
          have huniq : Γ = cov3.liftPath (γx : C(I, P3)) e.1 hγ0 := by
            apply DFunLike.coe_injective
            exact cov3.eq_of_comp_eq Γ.continuous (cov3.liftPath _ _ _).continuous
              (hΓlifts.trans (cov3.liftPath_lifts _ _ _).symm) 0
              (hΓ0.trans (cov3.liftPath_zero _ _ _).symm)
          exact congr_fun (congr_arg DFunLike.coe huniq) 1
        rw [heq_mono]
        exact cov3.monodromy_bijective ⟦γx⟧
      · have hout : x ∈ Uout := by
          have h1 : 2 ≤ x.1.1 ^ 2 + x.1.2 ^ 2 := not_lt.mp hin
          have h2 : ¬ x.1.1 ^ 2 + x.1.2 ^ 2 < 5 := fun hlt ↦ hann ⟨by linarith, hlt⟩
          have h3 : 5 ≤ x.1.1 ^ 2 + x.1.2 ^ 2 := not_lt.mp h2
          show (4 : ℝ) < x.1.1 ^ 2 + x.1.2 ^ 2
          linarith
        have hRx : R3piHomeo x = x := Subtype.ext (Rtwist_of_four_le (le_of_lt hout))
        refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
        · have hval : liftFwd a.1 = liftFwd b.1 := congr_arg Subtype.val hab
          rw [liftFwd_eq_id ((show pi3 a.1 = x from a.2).symm ▸ hout),
            liftFwd_eq_id ((show pi3 b.1 = x from b.2).symm ▸ hout)] at hval
          exact Subtype.ext hval
        · have hb_proj : pi3 b.1 = x := (show pi3 b.1 = R3piHomeo x from b.2).trans hRx
          refine ⟨⟨b.1, hb_proj⟩, ?_⟩
          apply Subtype.ext
          change liftFwd b.1 = b.1
          exact liftFwd_eq_id (hb_proj.symm ▸ hout)
  constructor
  · intro a b hab
    have hpx : pi3 a = pi3 b := R3piHomeo.injective (by rw [← pi3_liftFwd, ← pi3_liftFwd, hab])
    have hinj := (hfib (pi3 a)).1
    exact congr_arg Subtype.val (hinj (a₁ := ⟨a, rfl⟩) (a₂ := ⟨b, hpx.symm⟩) (Subtype.ext hab))
  · intro b
    obtain ⟨⟨a, ha⟩, hfa⟩ := (hfib (R3piHomeo.symm (pi3 b))).2 ⟨b, by simp⟩
    exact ⟨a, congr_arg Subtype.val hfa⟩

noncomputable def R3piLift : P3Cov ≃ₜ P3Cov :=
  homeomorphOfCoveringLift cov3 cov3 R3piHomeo liftFwd continuous_liftFwd bijective_liftFwd pi3_liftFwd

lemma pi3_R3piLift (e : P3Cov) : pi3 (R3piLift e) = R3piHomeo (pi3 e) :=
  pi3_liftFwd e

-- ============================================================================
-- 1. Product covering map A × P3Cov → A × P3 and reusable CocycleSliceHomeo
-- ============================================================================

lemma isCoveringMap_prod_P3 (A : Type) [TopologicalSpace A] :
    IsCoveringMap (Prod.map (id : A → A) pi3) := by
  intro ⟨a, q⟩
  obtain ⟨i, hqi⟩ := P3Cocycle.cover q
  let U : Set (A × P3) := Set.univ ×ˢ P3Cocycle.U i
  have hU_open : IsOpen U := isOpen_univ.prod (P3Cocycle.isOpen_U i)
  have hp_cont : Continuous (Prod.map (id : A → A) pi3) :=
    continuous_id.prodMap P3Cocycle.continuous_proj
  let tr : (Prod.map (id : A → A) pi3) ⁻¹' U ≃ₜ {x : A × P3 // x ∈ U} × Fin 3 :=
    { toFun := fun x ↦
        (⟨(x.1.1, ((P3Cocycle.trivInv i).symm ⟨x.1.2, x.2.2⟩).1.1),
          ⟨trivial, ((P3Cocycle.trivInv i).symm ⟨x.1.2, x.2.2⟩).1.2⟩⟩,
         ((P3Cocycle.trivInv i).symm ⟨x.1.2, x.2.2⟩).2)
      invFun := fun y ↦
        ⟨(y.1.1.1, P3Cocycle.mkPt i ⟨y.1.1.2, y.1.2.2⟩ y.2), ⟨trivial, y.1.2.2⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; dsimp only; refine Prod.ext rfl ?_
        exact congr_arg Subtype.val ((P3Cocycle.trivInv i).apply_symm_apply ⟨x.1.2, x.2.2⟩)
      right_inv := fun y ↦ by
        dsimp only
        have h := (P3Cocycle.trivInv i).symm_apply_apply (⟨y.1.1.2, y.1.2.2⟩, y.2)
        refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
        · exact congr_arg (fun z : {q : P3 // q ∈ P3Cocycle.U i} × Fin 3 ↦ z.1.1) h
        · exact congr_arg (fun z : {q : P3 // q ∈ P3Cocycle.U i} × Fin 3 ↦ z.2) h
      continuous_toFun := by
        have hsub : Continuous (fun x : (Prod.map (id : A → A) pi3) ⁻¹' U ↦
            (P3Cocycle.trivInv i).symm ⟨x.1.2, x.2.2⟩) :=
          (P3Cocycle.trivInv i).symm.continuous.comp
            (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
        exact (Continuous.subtype_mk
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_subtype_val.comp (continuous_fst.comp hsub))) _).prodMk
          (continuous_snd.comp hsub)
      continuous_invFun := Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((P3Cocycle.continuous_mkPt i).comp
            ((Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
              continuous_snd))) _ }
  have heven : IsEvenlyCovered (Prod.map (id : A → A) pi3) (a, q) (Fin 3) :=
    ⟨inferInstance, U, ⟨trivial, hqi⟩, hU_open, hU_open.preimage hp_cont, tr, fun x ↦ by
      refine Prod.ext rfl ?_
      exact congr_arg (fun z : pi3 ⁻¹' P3Cocycle.U i ↦ pi3 z.1)
        ((P3Cocycle.trivInv i).apply_symm_apply ⟨x.1.2, x.2.2⟩)⟩
  exact heven.to_isEvenlyCovered_preimage

/-- Reusable homeomorphism between a restricted cocycle covering `D.proj ⁻¹' W` and `A × P3Cov`
whenever `h : A × P3 ≃ₜ W` preserves the 3 open sets and `S₃` cocycle on the nose. -/
noncomputable def cocycleSliceHomeo {Y A : Type} [TopologicalSpace Y] [TopologicalSpace A]
    (D : CocycleData Y (Fin 3)) (W : Set Y) (a₀ : A)
    (h : A × P3 ≃ₜ W)
    (hU : ∀ (a : A) (q : P3) (i : Fin 3), (h (a, q)).1 ∈ D.U i ↔ q ∈ P3Cocycle.U i)
    (hg : ∀ (a : A) (q : P3) (i j : Fin 3), D.g i j (h (a, q)).1 = P3Cocycle.g i j q) :
    (D.proj ⁻¹' W) ≃ₜ A × P3Cov := by
  let q₀ : P3 := ⟨(0, 1), ⟨fun h ↦ by linarith [congr_arg Prod.snd h],
    fun h ↦ by linarith [congr_arg Prod.snd h], fun h ↦ by linarith [congr_arg Prod.snd h]⟩⟩
  have hq₀ : q₀ ∈ P3Cocycle.U 0 := fun ⟨hz, _⟩ ↦ by norm_num at hz
  let e₀ : A × P3Cov := (a₀, P3Cocycle.mkPt 0 ⟨q₀, hq₀⟩ 0)
  let invFun : A × P3Cov → D.proj ⁻¹' W := fun x ↦
    Quotient.liftOn x.2
      (fun r : P3Cocycle.Raw ↦
        (⟨D.mkPt r.1 ⟨(h (x.1, r.2.1.1)).1, (hU x.1 r.2.1.1 r.1).mpr r.2.1.2⟩ r.2.2,
          (h (x.1, r.2.1.1)).2⟩ : D.proj ⁻¹' W))
      (fun x₁ x₂ hrel ↦ by
        apply Subtype.ext
        apply Quotient.sound
        refine ⟨congr_arg (fun q ↦ (h (x.1, q)).1) hrel.1, ?_⟩
        rw [hrel.2, hg x.1 x₁.2.1.1 x₂.1 x₁.1])
  have hinv_mkPt : ∀ (a : A) (i : Fin 3) (q : {q : P3 // q ∈ P3Cocycle.U i}) (c : Fin 3),
      invFun (a, P3Cocycle.mkPt i q c) =
        ⟨D.mkPt i ⟨(h (a, q.1)).1, (hU a q.1 i).mpr q.2⟩ c, (h (a, q.1)).2⟩ := fun _ _ _ _ ↦ rfl
  let fwdRaw : D.Raw → A × P3Cov := fun x ↦
    open Classical in
    if hx : x.2.1.1 ∈ W then
      let aq := h.symm ⟨x.2.1.1, hx⟩
      have hq : aq.2 ∈ P3Cocycle.U x.1 := by
        have happ : (h aq).1 = x.2.1.1 := congr_arg Subtype.val (h.apply_symm_apply ⟨x.2.1.1, hx⟩)
        exact (hU aq.1 aq.2 x.1).mp (happ.symm ▸ x.2.1.2)
      (aq.1, P3Cocycle.mkPt x.1 ⟨aq.2, hq⟩ x.2.2)
    else e₀
  let fwdTot : D.Total → A × P3Cov :=
    Quotient.lift fwdRaw fun x₁ x₂ hrel ↦ by
      dsimp only [fwdRaw]
      by_cases hx₁ : x₁.2.1.1 ∈ W
      · have hx₂ : x₂.2.1.1 ∈ W := hrel.1 ▸ hx₁
        rw [dif_pos hx₁, dif_pos hx₂]
        have heq_aq : h.symm ⟨x₁.2.1.1, hx₁⟩ = h.symm ⟨x₂.2.1.1, hx₂⟩ :=
          congr_arg h.symm (Subtype.ext hrel.1)
        refine Prod.ext (congr_arg (fun z : A × P3 ↦ z.1) heq_aq) ?_
        apply Quotient.sound
        refine ⟨congr_arg (fun z : A × P3 ↦ z.2) heq_aq, ?_⟩
        rw [hrel.2]
        have happ : (h (h.symm ⟨x₁.2.1.1, hx₁⟩)).1 = x₁.2.1.1 :=
          congr_arg Subtype.val (h.apply_symm_apply ⟨x₁.2.1.1, hx₁⟩)
        have hgeq := hg (h.symm ⟨x₁.2.1.1, hx₁⟩).1 (h.symm ⟨x₁.2.1.1, hx₁⟩).2 x₂.1 x₁.1
        rw [happ] at hgeq
        rw [hgeq]
      · have hx₂ : x₂.2.1.1 ∉ W := hrel.1 ▸ hx₁
        rw [dif_neg hx₁, dif_neg hx₂]
  let toFun : D.proj ⁻¹' W → A × P3Cov := fun e ↦ fwdTot e.1
  have hto_mkPt : ∀ (i : Fin 3) (y : {y : Y // y ∈ D.U i}) (hy : y.1 ∈ W) (c : Fin 3),
      toFun ⟨D.mkPt i y c, hy⟩ =
        ((h.symm ⟨y.1, hy⟩).1,
         P3Cocycle.mkPt i ⟨(h.symm ⟨y.1, hy⟩).2,
           (hU (h.symm ⟨y.1, hy⟩).1 (h.symm ⟨y.1, hy⟩).2 i).mp
             ((congr_arg Subtype.val (h.apply_symm_apply ⟨y.1, hy⟩)).symm ▸ y.2)⟩ c) := by
    intro i y hy c
    change fwdRaw ⟨i, y, c⟩ = _
    dsimp only [fwdRaw]
    rw [dif_pos hy]
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨e, he⟩
    obtain ⟨⟨i, y, c⟩, rfl⟩ := Quotient.exists_rep e
    have hyW : y.1 ∈ W := he
    change invFun (toFun ⟨D.mkPt i y c, hyW⟩) = ⟨D.mkPt i y c, hyW⟩
    rw [hto_mkPt i y hyW c, hinv_mkPt]
    apply Subtype.ext
    have happ : (h (h.symm ⟨y.1, hyW⟩)).1 = y.1 :=
      congr_arg Subtype.val (h.apply_symm_apply ⟨y.1, hyW⟩)
    apply Quotient.sound
    refine ⟨happ, ?_⟩
    rw [D.g_self i _ ((hU _ _ i).mpr (Subtype.prop _))]; rfl
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨a, ep⟩
    obtain ⟨⟨i, q, c⟩, rfl⟩ := Quotient.exists_rep ep
    change toFun (invFun (a, P3Cocycle.mkPt i q c)) = (a, P3Cocycle.mkPt i q c)
    rw [hinv_mkPt, hto_mkPt]
    have hsymm : h.symm (h (a, q.1)) = (a, q.1) := h.symm_apply_apply (a, q.1)
    refine Prod.ext (congr_arg (fun z : A × P3 ↦ z.1) hsymm) ?_
    apply Quotient.sound
    refine ⟨congr_arg (fun z : A × P3 ↦ z.2) hsymm, ?_⟩
    rw [P3Cocycle.g_self i _ (Subtype.prop _)]; rfl
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨e, he⟩
    obtain ⟨⟨i, y, c⟩, rfl⟩ := Quotient.exists_rep e
    let O : Set (D.proj ⁻¹' W) := {x | D.proj x.1 ∈ D.U i}
    have hO_open : IsOpen O := ((D.isOpen_U i).preimage D.continuous_proj).preimage continuous_subtype_val
    have heO : (⟨D.mkPt i y c, he⟩ : D.proj ⁻¹' W) ∈ O := y.2
    let toChart : O → {z : Y // z ∈ D.U i} × Fin 3 := fun x ↦ (D.trivInv i).symm ⟨x.1.1, x.2⟩
    have htoChart_cont : Continuous toChart :=
      (D.trivInv i).symm.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    have htoChart_back : ∀ x : O, D.mkPt i (toChart x).1 (toChart x).2 = x.1.1 := fun x ↦
      congr_arg Subtype.val ((D.trivInv i).apply_symm_apply ⟨x.1.1, x.2⟩)
    have htoChart_W : ∀ x : O, (toChart x).1.1 ∈ W := fun x ↦ by
      have hp := congr_arg D.proj (htoChart_back x)
      rw [D.proj_mkPt] at hp; rw [hp]; exact x.1.2
    have hcont_O : Continuous (fun x : O ↦ toFun x.1) := by
      have hf : (fun x : O ↦ toFun x.1) = fun x : O ↦
          ((h.symm ⟨(toChart x).1.1, htoChart_W x⟩).1,
           P3Cocycle.mkPt i ⟨(h.symm ⟨(toChart x).1.1, htoChart_W x⟩).2,
             (hU _ _ i).mp ((congr_arg Subtype.val (h.apply_symm_apply ⟨(toChart x).1.1, htoChart_W x⟩)).symm ▸ (toChart x).1.2)⟩
             (toChart x).2) := by
        funext x
        have hx : x.1 = ⟨D.mkPt i (toChart x).1 (toChart x).2, htoChart_W x⟩ := Subtype.ext (htoChart_back x).symm
        rw [hx, hto_mkPt]
      rw [hf]
      have haq : Continuous (fun x : O ↦ h.symm ⟨(toChart x).1.1, htoChart_W x⟩) :=
        h.symm.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp htoChart_cont)) _)
      exact (continuous_fst.comp haq).prodMk
        ((P3Cocycle.continuous_mkPt i).comp
          ((Continuous.subtype_mk (continuous_snd.comp haq) _).prodMk (continuous_snd.comp htoChart_cont)))
    exact (continuousOn_iff_continuous_domRestrict.mpr hcont_O).continuousAt (hO_open.mem_nhds heO)
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a, ep⟩
    obtain ⟨⟨i, q, c⟩, rfl⟩ := Quotient.exists_rep ep
    let O : Set (A × P3Cov) := Set.univ ×ˢ (pi3 ⁻¹' P3Cocycle.U i)
    have hO_open : IsOpen O := isOpen_univ.prod ((P3Cocycle.isOpen_U i).preimage P3Cocycle.continuous_proj)
    have heO : (a, P3Cocycle.mkPt i q c) ∈ O := ⟨trivial, q.2⟩
    let toChart : O → {z : P3 // z ∈ P3Cocycle.U i} × Fin 3 := fun x ↦ (P3Cocycle.trivInv i).symm ⟨x.1.2, x.2.2⟩
    have htoChart_cont : Continuous toChart :=
      (P3Cocycle.trivInv i).symm.continuous.comp
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
    have htoChart_back : ∀ x : O, P3Cocycle.mkPt i (toChart x).1 (toChart x).2 = x.1.2 := fun x ↦
      congr_arg Subtype.val ((P3Cocycle.trivInv i).apply_symm_apply ⟨x.1.2, x.2.2⟩)
    have hcont_O : Continuous (fun x : O ↦ invFun x.1) := by
      have hf : (fun x : O ↦ invFun x.1) = fun x : O ↦
          ⟨D.mkPt i ⟨(h (x.1.1, (toChart x).1.1)).1, (hU x.1.1 (toChart x).1.1 i).mpr (toChart x).1.2⟩ (toChart x).2,
           (h (x.1.1, (toChart x).1.1)).2⟩ := by
        funext x
        have hx : x.1 = (x.1.1, P3Cocycle.mkPt i (toChart x).1 (toChart x).2) := Prod.ext rfl (htoChart_back x).symm
        rw [hx, hinv_mkPt]
      rw [hf]
      have hh : Continuous (fun x : O ↦ h (x.1.1, (toChart x).1.1)) :=
        h.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp htoChart_cont)))
      exact Continuous.subtype_mk
        ((D.continuous_mkPt i).comp
          ((Continuous.subtype_mk (continuous_subtype_val.comp hh) _).prodMk (continuous_snd.comp htoChart_cont))) _
    exact (continuousOn_iff_continuous_domRestrict.mpr hcont_O).continuousAt (hO_open.mem_nhds heO)
  exact {
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }

lemma cocycleSliceHomeo_symm_proj {Y A : Type} [TopologicalSpace Y] [TopologicalSpace A]
    (D : CocycleData Y (Fin 3)) (W : Set Y) (a₀ : A) (h : A × P3 ≃ₜ W)
    (hU : ∀ (a : A) (q : P3) (i : Fin 3), (h (a, q)).1 ∈ D.U i ↔ q ∈ P3Cocycle.U i)
    (hg : ∀ (a : A) (q : P3) (i j : Fin 3), D.g i j (h (a, q)).1 = P3Cocycle.g i j q)
    (x : A × P3Cov) :
    D.proj ((cocycleSliceHomeo D W a₀ h hU hg).symm x).1 = (h (x.1, pi3 x.2)).1 := by
  obtain ⟨a, ep⟩ := x
  obtain ⟨⟨i, q, c⟩, rfl⟩ := Quotient.exists_rep ep
  rfl

lemma cocycleSliceHomeo_proj {Y A : Type} [TopologicalSpace Y] [TopologicalSpace A]
    (D : CocycleData Y (Fin 3)) (W : Set Y) (a₀ : A) (h : A × P3 ≃ₜ W)
    (hU : ∀ (a : A) (q : P3) (i : Fin 3), (h (a, q)).1 ∈ D.U i ↔ q ∈ P3Cocycle.U i)
    (hg : ∀ (a : A) (q : P3) (i j : Fin 3), D.g i j (h (a, q)).1 = P3Cocycle.g i j q)
    (e : D.proj ⁻¹' W) :
    (h ((cocycleSliceHomeo D W a₀ h hU hg e).1, pi3 (cocycleSliceHomeo D W a₀ h hU hg e).2)).1 =
      D.proj e.1 := by
  have h1 := cocycleSliceHomeo_symm_proj D W a₀ h hU hg (cocycleSliceHomeo D W a₀ h hU hg e)
  rw [(cocycleSliceHomeo D W a₀ h hU hg).symm_apply_apply e] at h1
  exact h1.symm

-- ============================================================================
-- 2. U-turn profile uYHomeo and rhoExt
-- ============================================================================

noncomputable def uYHomeo : Set.Icc (0 : ℝ) 4 ≃ₜ Set.Icc (1 : ℝ) 3 := by
  let f : Set.Icc (0 : ℝ) 4 → Set.Icc (1 : ℝ) 3 :=
    fun u ↦ ⟨uY u.1, one_le_uY u.2.1 u.2.2, uY_le_three u.2.1 u.2.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ Subtype.ext (uY_strictMonoOn.injOn a.2 b.2 (congr_arg Subtype.val hab)),
      fun ⟨w, hw1, hw3⟩ ↦ ?_⟩
    have hiv := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4) contDiff_uY.continuous.continuousOn
    rw [uY_of_nonpos le_rfl, uY_of_four_le le_rfl] at hiv
    obtain ⟨u, hu, hwu⟩ := hiv ⟨hw1, hw3⟩
    exact ⟨⟨u, hu⟩, Subtype.ext hwu⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
    (Continuous.subtype_mk (contDiff_uY.continuous.comp continuous_subtype_val) _)

lemma uY_uYHomeo_symm (w : Set.Icc (1 : ℝ) 3) : uY (uYHomeo.symm w).1 = w.1 :=
  congr_arg Subtype.val (uYHomeo.apply_symm_apply w)

lemma uYHomeo_symm_one : (uYHomeo.symm ⟨1, by norm_num, by norm_num⟩).1 = 0 := by
  have h : uYHomeo ⟨0, by norm_num, by norm_num⟩ = ⟨1, by norm_num, by norm_num⟩ :=
    Subtype.ext (uY_of_nonpos le_rfl)
  have heq : uYHomeo.symm ⟨1, by norm_num, by norm_num⟩ = ⟨0, by norm_num, by norm_num⟩ :=
    uYHomeo.injective (by rw [uYHomeo.apply_symm_apply, h])
  exact congr_arg Subtype.val heq

lemma uYHomeo_symm_three : (uYHomeo.symm ⟨3, by norm_num, by norm_num⟩).1 = 4 := by
  have h : uYHomeo ⟨4, by norm_num, by norm_num⟩ = ⟨3, by norm_num, by norm_num⟩ :=
    Subtype.ext (uY_of_four_le le_rfl)
  have heq : uYHomeo.symm ⟨3, by norm_num, by norm_num⟩ = ⟨4, by norm_num, by norm_num⟩ :=
    uYHomeo.injective (by rw [uYHomeo.apply_symm_apply, h])
  exact congr_arg Subtype.val heq

noncomputable def rhoExt (w : ℝ) : ℝ :=
  uX (uYHomeo.symm (Set.projIcc 1 3 (by norm_num) w)).1

lemma continuous_rhoExt : Continuous rhoExt :=
  contDiff_uX.continuous.comp (continuous_subtype_val.comp (uYHomeo.symm.continuous.comp continuous_projIcc))

lemma six_le_rhoExt (w : ℝ) : 6 ≤ rhoExt w :=
  six_le_uX (uYHomeo.symm _).2.1 (uYHomeo.symm _).2.2

lemma rhoExt_one : rhoExt 1 = 6 := by
  unfold rhoExt
  have hp : Set.projIcc (1 : ℝ) 3 (by norm_num) 1 = ⟨1, by norm_num, by norm_num⟩ :=
    Set.projIcc_of_mem (by norm_num) ⟨le_rfl, by norm_num⟩
  rw [hp, uYHomeo_symm_one, uX_of_le (by norm_num)]; norm_num

lemma rhoExt_three : rhoExt 3 = 6 := by
  unfold rhoExt
  have hp : Set.projIcc (1 : ℝ) 3 (by norm_num) 3 = ⟨3, by norm_num, by norm_num⟩ :=
    Set.projIcc_of_mem (by norm_num) ⟨by norm_num, le_rfl⟩
  rw [hp, uYHomeo_symm_three, uX_of_ge (by norm_num)]; norm_num

lemma rhoExt_mem_range_gamma {w : ℝ} (h1 : 1 ≤ w) (h3 : w ≤ 3) :
    (rhoExt w, w, 0) ∈ Set.range gamma := by
  let u := uYHomeo.symm ⟨w, h1, h3⟩
  refine ⟨6 + u.1, ?_⟩
  rw [gamma_eq_piece2 (by linarith [u.2.1]) (by linarith [u.2.2]), add_sub_cancel_left]
  have hp : Set.projIcc (1 : ℝ) 3 (by norm_num) w = ⟨w, h1, h3⟩ := Set.projIcc_of_mem (by norm_num) ⟨h1, h3⟩
  refine Prod.ext ?_ (Prod.ext (uY_uYHomeo_symm ⟨w, h1, h3⟩) rfl)
  unfold rhoExt; rw [hp]

lemma leftArc_mem_range_gamma {w : ℝ} (h1 : 1 ≤ w) (h3 : w ≤ 3) :
    (6 - rhoExt (4 - w), w, 0) ∈ Set.range gamma := by
  let u := uYHomeo.symm ⟨4 - w, by linarith, by linarith⟩
  refine ⟨16 + u.1, ?_⟩
  rw [gamma_eq_piece4 (by linarith [u.2.1]) (by linarith [u.2.2]), add_sub_cancel_left]
  have hp : Set.projIcc (1 : ℝ) 3 (by norm_num) (4 - w) = ⟨4 - w, by linarith, by linarith⟩ :=
    Set.projIcc_of_mem (by norm_num) ⟨by linarith, by linarith⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · unfold rhoExt; rw [hp]
  · rw [uY_uYHomeo_symm ⟨4 - w, by linarith, by linarith⟩]; ring

-- ============================================================================
-- 3. Knot complement KCompl and three slabs: LeftSet, MidSet, RightSet
-- ============================================================================

abbrev KCompl := {p : ℝ × ℝ × ℝ // p ∉ Set.range gamma}

def LMSet : Set KCompl := {p | p.1.1 < 6}
def RightSet : Set KCompl := {p | 5 < p.1.1}

lemma isOpen_LMSet : IsOpen LMSet :=
  isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const

lemma isOpen_RightSet : IsOpen RightSet :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)

def LeftSet : Set LMSet := {p | p.1.1.1 < 1}
def MidSet : Set LMSet := {p | 0 < p.1.1.1}

lemma isOpen_LeftSet : IsOpen LeftSet :=
  isOpen_lt (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const

lemma isOpen_MidSet : IsOpen MidSet :=
  isOpen_lt continuous_const (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))

-- Characterization of Set.range gamma in the middle slab (0 < x < 6)
lemma mid_not_mem_range_gamma_iff {x : ℝ} (h0 : 0 < x) (h6 : x < 6) (q : ℝ × ℝ) :
    (x, Rtwist (theta x) q) ∉ Set.range gamma ↔ inP3 q := by
  have h1 : Rtwist (theta x) (-1, 0) = (-Real.cos (theta x), -Real.sin (theta x)) := by
    rw [Rtwist_of_le_two (by norm_num)]; unfold rot2; refine Prod.ext (by ring) (by ring)
  have h2 : Rtwist (theta x) (1, 0) = (Real.cos (theta x), Real.sin (theta x)) := by
    rw [Rtwist_of_le_two (by norm_num)]; unfold rot2; refine Prod.ext (by ring) (by ring)
  have h3 : Rtwist (theta x) (3, 0) = (3, 0) := Rtwist_of_four_le (by norm_num)
  have hRinj : Function.Injective (Rtwist (theta x)) := fun a b hab ↦ by
    have := congr_arg (Rtwist (-(theta x))) hab
    rwa [← Rtwist_add, ← Rtwist_add, neg_add_cancel, Rtwist_zero, Rtwist_zero] at this
  constructor
  · intro hnot
    refine ⟨fun hq ↦ hnot ⟨x, ?_⟩, fun hq ↦ hnot ⟨x + 20, ?_⟩, fun hq ↦ hnot ⟨16 - x, ?_⟩⟩
    · rw [hq, h1, gamma_eq_piece1 h6.le]
    · rw [hq, h2, gamma_eq_piece5 (by linarith), add_sub_cancel_right]
    · rw [hq, h3, gamma_eq_piece3 (by linarith) (by linarith)]; refine Prod.ext (by ring) rfl
  · intro hq ⟨s, hs⟩
    by_cases hs6 : s ≤ 6
    · rw [gamma_eq_piece1 hs6] at hs
      have hx : s = x := congr_arg Prod.fst hs
      subst hx
      have hyz : Rtwist (theta s) (-1, 0) = Rtwist (theta s) q := by
        rw [h1]; exact congr_arg Prod.snd hs
      exact hq.1 (hRinj hyz).symm
    · by_cases hs10 : s ≤ 10
      · rw [gamma_eq_piece2 (by linarith) (by linarith)] at hs
        have hx : uX (s - 6) = x := congr_arg Prod.fst hs
        linarith [six_le_uX (by linarith : 0 ≤ s - 6) (by linarith : s - 6 ≤ 4)]
      · by_cases hs16 : s ≤ 16
        · rw [gamma_eq_piece3 (by linarith) hs16] at hs
          have hyz : Rtwist (theta x) (3, 0) = Rtwist (theta x) q := by
            rw [h3]; exact congr_arg Prod.snd hs
          exact hq.2.2 (hRinj hyz).symm
        · by_cases hs20 : s ≤ 20
          · rw [gamma_eq_piece4 (by linarith) (by linarith)] at hs
            have hx : 6 - uX (s - 16) = x := congr_arg Prod.fst hs
            linarith [six_le_uX (by linarith : 0 ≤ s - 16) (by linarith : s - 16 ≤ 4)]
          · rw [gamma_eq_piece5 (by linarith)] at hs
            have hx : s - 20 = x := congr_arg Prod.fst hs
            have hs2 := congr_arg Prod.snd hs
            dsimp only at hs2
            rw [hx] at hs2
            have hyz : Rtwist (theta x) (1, 0) = Rtwist (theta x) q := by rw [h2]; exact hs2
            exact hq.2.1 (hRinj hyz).symm

lemma MidHomeo_inv_inP3 (p : MidSet) : inP3 (Rtwist (-(theta p.1.1.1.1)) p.1.1.1.2) := by
  have hback : Rtwist (theta p.1.1.1.1) (Rtwist (-(theta p.1.1.1.1)) p.1.1.1.2) = p.1.1.1.2 := by
    rw [← Rtwist_add, add_neg_cancel, Rtwist_zero]
  exact (mid_not_mem_range_gamma_iff p.2 p.1.2 _).mp (hback.symm ▸ p.1.1.2)

noncomputable def MidHomeo : {x : ℝ // 0 < x ∧ x < 6} × P3 ≃ₜ MidSet where
  toFun xq :=
    ⟨⟨⟨(xq.1.1, Rtwist (theta xq.1.1) xq.2.1),
      (mid_not_mem_range_gamma_iff xq.1.2.1 xq.1.2.2 xq.2.1).mpr xq.2.2⟩, xq.1.2.2⟩, xq.1.2.1⟩
  invFun p := (⟨p.1.1.1.1, p.2, p.1.2⟩, ⟨Rtwist (-(theta p.1.1.1.1)) p.1.1.1.2, MidHomeo_inv_inP3 p⟩)
  left_inv xq := Prod.ext (Subtype.ext rfl)
    (Subtype.ext (by dsimp; rw [← Rtwist_add, neg_add_cancel, Rtwist_zero]))
  right_inv p := Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl
    (by dsimp; rw [← Rtwist_add, add_neg_cancel, Rtwist_zero]))))
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_Rtwist.comp
        ((contDiff_theta.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd)))) _) _) _
  continuous_invFun :=
    (Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))) _).prodMk
    (Continuous.subtype_mk (continuous_Rtwist.comp
      (((contDiff_theta.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))).neg).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))) MidHomeo_inv_inP3)

-- ============================================================================
-- 4. LeftCocycle on LeftSet and RightCocycle on RightSet
-- ============================================================================

def LeftU : Fin 3 → Set LeftSet
  | 0 => {p | ¬ (p.1.1.1.2.2 = 0 ∧ (p.1.1.1.2.1 ≤ -1 ∨
            (1 ≤ p.1.1.1.2.1 ∧ p.1.1.1.2.1 ≤ 3 ∧ 6 - rhoExt (4 - p.1.1.1.2.1) ≤ p.1.1.1.1)))}
  | 1 => {p | p.1.1.1.2.1 < -1}
  | 2 => {p | 1 < p.1.1.1.2.1 ∧ p.1.1.1.2.1 < 3 ∧ 6 - rhoExt (4 - p.1.1.1.2.1) < p.1.1.1.1}

noncomputable def Leftg (i j : Fin 3) (p : LeftSet) : Equiv.Perm (Fin 3) :=
  match i, j with
  | 0, 1 => if 0 < p.1.1.1.2.2 then 1 else tau0
  | 1, 0 => if 0 < p.1.1.1.2.2 then 1 else tau0
  | 0, 2 => if 0 < p.1.1.1.2.2 then 1 else tau2
  | 2, 0 => if 0 < p.1.1.1.2.2 then 1 else tau2
  | _, _ => 1

noncomputable def LeftCocycle : CocycleData LeftSet (Fin 3) where
  U := LeftU
  isOpen_U := fun i ↦ by
    have hval : Continuous (fun p : LeftSet ↦ p.1.1.1) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hx : Continuous (fun p : LeftSet ↦ p.1.1.1.1) := continuous_fst.comp hval
    have hy : Continuous (fun p : LeftSet ↦ p.1.1.1.2.1) := continuous_fst.comp (continuous_snd.comp hval)
    have hz : Continuous (fun p : LeftSet ↦ p.1.1.1.2.2) := continuous_snd.comp (continuous_snd.comp hval)
    have hbd : Continuous (fun p : LeftSet ↦ 6 - rhoExt (4 - p.1.1.1.2.1)) :=
      continuous_const.sub (continuous_rhoExt.comp (continuous_const.sub hy))
    fin_cases i
    · change IsOpen ({p : LeftSet | p.1.1.1.2.2 = 0 ∧ (p.1.1.1.2.1 ≤ -1 ∨
        (1 ≤ p.1.1.1.2.1 ∧ p.1.1.1.2.1 ≤ 3 ∧ 6 - rhoExt (4 - p.1.1.1.2.1) ≤ p.1.1.1.1))}ᶜ)
      rw [isOpen_compl_iff]
      exact (isClosed_eq hz continuous_const).inter
        ((isClosed_le hy continuous_const).union
          ((isClosed_le continuous_const hy).inter ((isClosed_le hy continuous_const).inter (isClosed_le hbd hx))))
    · exact isOpen_lt hy continuous_const
    · exact (isOpen_lt continuous_const hy).inter ((isOpen_lt hy continuous_const).inter (isOpen_lt hbd hx))
  cover := fun ⟨⟨⟨⟨x, y, z⟩, hnot⟩, _⟩, hx1⟩ ↦ by
    have hx1' : x < 1 := hx1
    by_cases h0 : ¬ (z = 0 ∧ (y ≤ -1 ∨ (1 ≤ y ∧ y ≤ 3 ∧ 6 - rhoExt (4 - y) ≤ x)))
    · exact ⟨0, h0⟩
    · push Not at h0
      rcases h0 with ⟨rfl, hy | ⟨hy1, hy3, hxb⟩⟩
      · refine ⟨1, lt_of_le_of_ne hy fun heq ↦ hnot ⟨x, ?_⟩⟩
        rw [heq, gamma_of_le_one (le_of_lt hx1')]
      · refine ⟨2, lt_of_le_of_ne hy1 fun heq ↦ ?_, lt_of_le_of_ne hy3 fun heq ↦ ?_,
            lt_of_le_of_ne hxb fun heq ↦ ?_⟩
        · subst heq
          have hx0 : 0 ≤ x := by
            have h3 : (4 : ℝ) - 1 = 3 := by norm_num
            rw [h3, rhoExt_three] at hxb; linarith
          exact hnot ⟨x + 20, by
            rw [gamma_eq_piece5 (by linarith), add_sub_cancel_right, theta_of_le_one (le_of_lt hx1'),
              Real.cos_zero, Real.sin_zero]⟩
        · subst heq
          have hx0 : 0 ≤ x := by
            have h1 : (4 : ℝ) - 3 = 1 := by norm_num
            rw [h1, rhoExt_one] at hxb; linarith
          exact hnot ⟨16 - x, by
            rw [gamma_eq_piece3 (by linarith) (by linarith)]; refine Prod.ext (by ring) rfl⟩
        · dsimp only at heq
          rw [← heq] at hnot
          exact hnot (leftArc_mem_range_gamma hy1 hy3)
  g := Leftg
  locConst := fun i j p hi hj ↦ by
    have hz_cont : Continuous (fun q : LeftSet ↦ q.1.1.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
    have hhelper : ∀ (c : Equiv.Perm (Fin 3)) (hz : p.1.1.1.2.2 ≠ 0),
        ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W,
          (if 0 < q.1.1.1.2.2 then (1 : Equiv.Perm (Fin 3)) else c) = (if 0 < p.1.1.1.2.2 then 1 else c) := by
      intro c hz
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · refine ⟨{q : LeftSet | q.1.1.1.2.2 < 0}, isOpen_lt hz_cont continuous_const, hlt,
          fun q (hq : q.1.1.1.2.2 < 0) ↦ by rw [if_neg (not_lt.mpr hq.le), if_neg (not_lt.mpr hlt.le)]⟩
      · refine ⟨{q : LeftSet | 0 < q.1.1.1.2.2}, isOpen_lt continuous_const hz_cont, hgt,
          fun q (hq : 0 < q.1.1.1.2.2) ↦ by rw [if_pos hq, if_pos hgt]⟩
    fin_cases i <;> fin_cases j
    all_goals try exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ ↦ rfl⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau0 (fun h0 ↦ hi ⟨h0, Or.inl (le_of_lt hj)⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau2 (fun h0 ↦ hi ⟨h0, Or.inr ⟨le_of_lt hj.1, le_of_lt hj.2.1, le_of_lt hj.2.2⟩⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau0 (fun h0 ↦ hj ⟨h0, Or.inl (le_of_lt hi)⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau2 (fun h0 ↦ hj ⟨h0, Or.inr ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
  g_self := fun i _ _ ↦ by fin_cases i <;> rfl
  g_comp := fun i j k p hi hj hk ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals try (dsimp [Leftg]; split_ifs <;> simp [tau0_mul_tau0, tau2_mul_tau2])
    all_goals (exfalso; dsimp [LeftU] at hi hj hk; linarith)

abbrev LeftCov := LeftCocycle.Total

def RightU : Fin 3 → Set RightSet
  | 0 => {p | ¬ (p.1.1.2.2 = 0 ∧ (p.1.1.2.1 ≤ -1 ∨
            (1 ≤ p.1.1.2.1 ∧ p.1.1.2.1 ≤ 3 ∧ p.1.1.1 ≤ rhoExt p.1.1.2.1)))}
  | 1 => {p | p.1.1.2.1 < -1}
  | 2 => {p | 1 < p.1.1.2.1 ∧ p.1.1.2.1 < 3 ∧ p.1.1.1 < rhoExt p.1.1.2.1}

noncomputable def Rightg (i j : Fin 3) (p : RightSet) : Equiv.Perm (Fin 3) :=
  match i, j with
  | 0, 1 => if 0 < p.1.1.2.2 then 1 else tau0
  | 1, 0 => if 0 < p.1.1.2.2 then 1 else tau0
  | 0, 2 => if 0 < p.1.1.2.2 then 1 else tau2
  | 2, 0 => if 0 < p.1.1.2.2 then 1 else tau2
  | _, _ => 1

noncomputable def RightCocycle : CocycleData RightSet (Fin 3) where
  U := RightU
  isOpen_U := fun i ↦ by
    have hval : Continuous (fun p : RightSet ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hx : Continuous (fun p : RightSet ↦ p.1.1.1) := continuous_fst.comp hval
    have hy : Continuous (fun p : RightSet ↦ p.1.1.2.1) := continuous_fst.comp (continuous_snd.comp hval)
    have hz : Continuous (fun p : RightSet ↦ p.1.1.2.2) := continuous_snd.comp (continuous_snd.comp hval)
    have hbd : Continuous (fun p : RightSet ↦ rhoExt p.1.1.2.1) := continuous_rhoExt.comp hy
    fin_cases i
    · change IsOpen ({p : RightSet | p.1.1.2.2 = 0 ∧ (p.1.1.2.1 ≤ -1 ∨
        (1 ≤ p.1.1.2.1 ∧ p.1.1.2.1 ≤ 3 ∧ p.1.1.1 ≤ rhoExt p.1.1.2.1))}ᶜ)
      rw [isOpen_compl_iff]
      exact (isClosed_eq hz continuous_const).inter
        ((isClosed_le hy continuous_const).union
          ((isClosed_le continuous_const hy).inter ((isClosed_le hy continuous_const).inter (isClosed_le hx hbd))))
    · exact isOpen_lt hy continuous_const
    · exact (isOpen_lt continuous_const hy).inter ((isOpen_lt hy continuous_const).inter (isOpen_lt hx hbd))
  cover := fun ⟨⟨⟨x, y, z⟩, hnot⟩, hx5⟩ ↦ by
    have hx5' : 5 < x := hx5
    by_cases h0 : ¬ (z = 0 ∧ (y ≤ -1 ∨ (1 ≤ y ∧ y ≤ 3 ∧ x ≤ rhoExt y)))
    · exact ⟨0, h0⟩
    · push Not at h0
      rcases h0 with ⟨rfl, hy | ⟨hy1, hy3, hxb⟩⟩
      · refine ⟨1, lt_of_le_of_ne hy fun heq ↦ hnot ⟨x + 20, ?_⟩⟩
        rw [heq, gamma_of_ge_25 (by linarith), add_sub_cancel_right]
      · refine ⟨2, lt_of_le_of_ne hy1 fun heq ↦ ?_, lt_of_le_of_ne hy3 fun heq ↦ ?_,
            lt_of_le_of_ne hxb fun heq ↦ ?_⟩
        · subst heq
          rw [rhoExt_one] at hxb
          exact hnot ⟨x, by
            rw [gamma_eq_piece1 hxb, theta_of_five_le (le_of_lt hx5'), cos_three_pi, sin_three_pi]
            refine Prod.ext rfl (Prod.ext (by norm_num) (by norm_num))⟩
        · subst heq
          rw [rhoExt_three] at hxb
          exact hnot ⟨16 - x, by
            rw [gamma_eq_piece3 (by linarith) (by linarith)]; refine Prod.ext (by ring) rfl⟩
        · dsimp only at heq
          rw [heq] at hnot
          exact hnot (rhoExt_mem_range_gamma hy1 hy3)
  g := Rightg
  locConst := fun i j p hi hj ↦ by
    have hz_cont : Continuous (fun q : RightSet ↦ q.1.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hhelper : ∀ (c : Equiv.Perm (Fin 3)) (hz : p.1.1.2.2 ≠ 0),
        ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W,
          (if 0 < q.1.1.2.2 then (1 : Equiv.Perm (Fin 3)) else c) = (if 0 < p.1.1.2.2 then 1 else c) := by
      intro c hz
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · refine ⟨{q : RightSet | q.1.1.2.2 < 0}, isOpen_lt hz_cont continuous_const, hlt,
          fun q (hq : q.1.1.2.2 < 0) ↦ by rw [if_neg (not_lt.mpr hq.le), if_neg (not_lt.mpr hlt.le)]⟩
      · refine ⟨{q : RightSet | 0 < q.1.1.2.2}, isOpen_lt continuous_const hz_cont, hgt,
          fun q (hq : 0 < q.1.1.2.2) ↦ by rw [if_pos hq, if_pos hgt]⟩
    fin_cases i <;> fin_cases j
    all_goals try exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ ↦ rfl⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau0 (fun h0 ↦ hi ⟨h0, Or.inl (le_of_lt hj)⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau2 (fun h0 ↦ hi ⟨h0, Or.inr ⟨le_of_lt hj.1, le_of_lt hj.2.1, le_of_lt hj.2.2⟩⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau0 (fun h0 ↦ hj ⟨h0, Or.inl (le_of_lt hi)⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
    · obtain ⟨W, hW, hpW, heq⟩ := hhelper tau2 (fun h0 ↦ hj ⟨h0, Or.inr ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩⟩)
      exact ⟨W, hW, hpW, fun q hq _ _ ↦ heq q hq⟩
  g_self := fun i _ _ ↦ by fin_cases i <;> rfl
  g_comp := fun i j k p hi hj hk ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals try (dsimp [Rightg]; split_ifs <;> simp [tau0_mul_tau0, tau2_mul_tau2])
    all_goals (exfalso; dsimp [RightU] at hi hj hk; linarith)

abbrev RightCov := RightCocycle.Total

-- ============================================================================
-- 5. Gluing LMGlue (Left + Mid) and KnotGlue (LM + Right)
-- ============================================================================

abbrev MidCov := {x : ℝ // 0 < x ∧ x < 6} × P3Cov

noncomputable def pMid : MidCov → MidSet :=
  fun m ↦ MidHomeo (m.1, pi3 m.2)

lemma covMid : IsCoveringMap pMid :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr
    ((isCoveringMap_prod_P3 {x : ℝ // 0 < x ∧ x < 6}).isCoveringMapOn.homeomorph_comp MidHomeo)

-- Overlap (0, 1) between LeftSet and MidSet
lemma leftOverlap_mem_KCompl (xq : {x : ℝ // 0 < x ∧ x < 1} × P3) :
    (xq.1.1, xq.2.1.1, xq.2.1.2) ∉ Set.range gamma := by
  have h := (mid_not_mem_range_gamma_iff xq.1.2.1 (by linarith [xq.1.2.2]) xq.2.1).mpr xq.2.2
  rwa [theta_of_le_one (le_of_lt xq.1.2.2), Rtwist_zero] at h

lemma leftOverlap_inv_inP3 (p : {p : LeftSet // p.1 ∈ MidSet}) : inP3 p.1.1.1.1.2 := by
  have hx1 : p.1.1.1.1.1 < 1 := p.1.2
  have hx0 : 0 < p.1.1.1.1.1 := p.2
  have h := p.1.1.1.2
  have ht : Rtwist (theta p.1.1.1.1.1) p.1.1.1.1.2 = p.1.1.1.1.2 := by
    rw [theta_of_le_one (le_of_lt hx1), Rtwist_zero]
  exact (mid_not_mem_range_gamma_iff hx0 (by linarith) _).mp (ht.symm ▸ h)

noncomputable def leftOverlapHomeo :
    {x : ℝ // 0 < x ∧ x < 1} × P3 ≃ₜ {p : LeftSet // p.1 ∈ MidSet} where
  toFun xq :=
    ⟨⟨⟨⟨(xq.1.1, xq.2.1.1, xq.2.1.2), leftOverlap_mem_KCompl xq⟩,
      by show xq.1.1 < 6; linarith [xq.1.2.2]⟩, xq.1.2.2⟩, xq.1.2.1⟩
  invFun p := (⟨p.1.1.1.1.1, p.2, p.1.2⟩, ⟨p.1.1.1.1.2, leftOverlap_inv_inP3 p⟩)
  left_inv xq := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv p := Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext rfl)))
  continuous_toFun := Continuous.subtype_mk
    (Continuous.subtype_mk
      (Continuous.subtype_mk
        (Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
          leftOverlap_mem_KCompl)
        (fun xq ↦ by show xq.1.1 < 6; linarith [xq.1.2.2]))
      (fun xq ↦ xq.1.2.2))
    (fun xq ↦ xq.1.2.1)
  continuous_invFun :=
    (Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))
      (fun p ↦ ⟨p.2, p.1.2⟩)).prodMk
    (Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))
      leftOverlap_inv_inP3)

lemma leftOverlap_U (x : {x : ℝ // 0 < x ∧ x < 1}) (q : P3) (i : Fin 3) :
    (leftOverlapHomeo (x, q)).1 ∈ LeftCocycle.U i ↔ q ∈ P3Cocycle.U i := by
  fin_cases i
  · change ¬ (q.1.2 = 0 ∧ (q.1.1 ≤ -1 ∨ (1 ≤ q.1.1 ∧ q.1.1 ≤ 3 ∧ 6 - rhoExt (4 - q.1.1) ≤ x.1))) ↔
           ¬ (q.1.2 = 0 ∧ (q.1.1 ≤ -1 ∨ (1 ≤ q.1.1 ∧ q.1.1 ≤ 3)))
    have hx : 6 - rhoExt (4 - q.1.1) ≤ x.1 := by linarith [six_le_rhoExt (4 - q.1.1), x.2.1]
    simp [hx]
  · rfl
  · change (1 < q.1.1 ∧ q.1.1 < 3 ∧ 6 - rhoExt (4 - q.1.1) < x.1) ↔ (1 < q.1.1 ∧ q.1.1 < 3)
    have hx : 6 - rhoExt (4 - q.1.1) < x.1 := by linarith [six_le_rhoExt (4 - q.1.1), x.2.1]
    simp [hx]

lemma leftOverlap_g (x : {x : ℝ // 0 < x ∧ x < 1}) (q : P3) (i j : Fin 3) :
    LeftCocycle.g i j (leftOverlapHomeo (x, q)).1 = P3Cocycle.g i j q := by
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def leftSlice :
    {e : LeftCov // (LeftCocycle.proj e).1 ∈ MidSet} ≃ₜ {x : ℝ // 0 < x ∧ x < 1} × P3Cov :=
  cocycleSliceHomeo LeftCocycle {p : LeftSet | p.1 ∈ MidSet}
    ⟨1 / 2, by norm_num, by norm_num⟩ leftOverlapHomeo leftOverlap_U leftOverlap_g

noncomputable def leftToMidOverlap :
    {e : LeftCov // (LeftCocycle.proj e).1 ∈ MidSet} ≃ₜ {m : MidCov // (pMid m).1 ∈ LeftSet} :=
  let e2 : {x : ℝ // 0 < x ∧ x < 1} × P3Cov ≃ₜ {m : MidCov // (pMid m).1 ∈ LeftSet} :=
    { toFun := fun x ↦ ⟨(⟨x.1.1, x.1.2.1, by linarith [x.1.2.2]⟩, x.2), x.1.2.2⟩
      invFun := fun y ↦ (⟨y.1.1.1, y.1.1.2.1, y.2⟩, y.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst)
          (fun x ↦ ⟨x.1.2.1, by change x.1.1 < 6; linarith [x.1.2.2]⟩)).prodMk continuous_snd) (fun x ↦ x.1.2.2)
      continuous_invFun :=
        (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
          (fun y ↦ ⟨y.1.1.2.1, y.2⟩)).prodMk
        (continuous_snd.comp continuous_subtype_val) }
  leftSlice.trans e2

noncomputable def LMGlue : GlueData LMSet LeftCov MidCov where
  U₁ := LeftSet
  U₂ := MidSet
  isOpen_U₁ := isOpen_LeftSet
  isOpen_U₂ := isOpen_MidSet
  cover := fun p ↦ by
    by_cases h : p.1.1.1 < 1
    · exact Or.inl h
    · exact Or.inr (by show 0 < p.1.1.1; linarith)
  p₁ := LeftCocycle.proj
  p₂ := pMid
  cov₁ := LeftCocycle.isCoveringMap
  cov₂ := covMid
  ψ := leftToMidOverlap
  ψ_proj := fun e ↦ by
    have h1 := cocycleSliceHomeo_proj LeftCocycle {p : LeftSet | p.1 ∈ MidSet}
      ⟨1 / 2, by norm_num, by norm_num⟩ leftOverlapHomeo leftOverlap_U leftOverlap_g e
    have h1_val : ((leftSlice e).1.1, (pi3 (leftSlice e).2).1.1, (pi3 (leftSlice e).2).1.2) =
        (LeftCocycle.proj e.1).1.1.1 :=
      congr_arg (fun p : LeftSet ↦ p.1.1.1) h1
    apply Subtype.ext; apply Subtype.ext
    change ((leftSlice e).1.1, Rtwist (theta (leftSlice e).1.1) (pi3 (leftSlice e).2).1) =
      (LeftCocycle.proj e.1).1.1.1
    rw [theta_of_le_one (le_of_lt (leftSlice e).1.2.2), Rtwist_zero]
    exact h1_val

-- Overlap (5, 6) between LMSet and RightSet
lemma rightOverlap_mem_KCompl (xq : {x : ℝ // 5 < x ∧ x < 6} × P3) :
    (xq.1.1, xq.2.1.1, xq.2.1.2) ∉ Set.range gamma := by
  have h := (mid_not_mem_range_gamma_iff (by linarith [xq.1.2.1]) xq.1.2.2
    (R3piHomeo.symm xq.2).1).mpr (R3piHomeo.symm xq.2).2
  rw [theta_of_five_le (le_of_lt xq.1.2.1)] at h
  have hback : Rtwist (3 * Real.pi) (R3piHomeo.symm xq.2).1 = xq.2.1 :=
    congr_arg Subtype.val (R3piHomeo.apply_symm_apply xq.2)
  rwa [hback] at h

lemma rightOverlap_inv_inP3 (p : {p : RightSet // p.1 ∈ LMSet}) : inP3 p.1.1.1.2 := by
  have hx5 : 5 < p.1.1.1.1 := p.1.2
  have hx6 : p.1.1.1.1 < 6 := p.2
  have h : inP3 (Rtwist (-(3 * Real.pi)) p.1.1.1.2) := by
    have hback : Rtwist (theta p.1.1.1.1) (Rtwist (-(3 * Real.pi)) p.1.1.1.2) = p.1.1.1.2 := by
      rw [theta_of_five_le (le_of_lt hx5), ← Rtwist_add, add_neg_cancel, Rtwist_zero]
    exact (mid_not_mem_range_gamma_iff (by linarith) hx6 _).mp (hback.symm ▸ p.1.1.2)
  have h2 := Rtwist_three_pi_inP3 h
  rwa [← Rtwist_add, add_neg_cancel, Rtwist_zero] at h2

noncomputable def rightOverlapHomeo :
    {x : ℝ // 5 < x ∧ x < 6} × P3 ≃ₜ {p : RightSet // p.1 ∈ LMSet} where
  toFun xq := ⟨⟨⟨(xq.1.1, xq.2.1.1, xq.2.1.2), rightOverlap_mem_KCompl xq⟩, xq.1.2.1⟩, xq.1.2.2⟩
  invFun p := (⟨p.1.1.1.1, p.1.2, p.2⟩, ⟨p.1.1.1.2, rightOverlap_inv_inP3 p⟩)
  left_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  continuous_toFun := Continuous.subtype_mk
    (Continuous.subtype_mk
      (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
        rightOverlap_mem_KCompl)
      (fun xq ↦ xq.1.2.1))
    (fun xq ↦ xq.1.2.2)
  continuous_invFun :=
    (Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
      (fun p ↦ ⟨p.1.2, p.2⟩)).prodMk
    (Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
      rightOverlap_inv_inP3)

lemma rightOverlap_U (x : {x : ℝ // 5 < x ∧ x < 6}) (q : P3) (i : Fin 3) :
    (rightOverlapHomeo (x, q)).1 ∈ RightCocycle.U i ↔ q ∈ P3Cocycle.U i := by
  fin_cases i
  · change ¬ (q.1.2 = 0 ∧ (q.1.1 ≤ -1 ∨ (1 ≤ q.1.1 ∧ q.1.1 ≤ 3 ∧ x.1 ≤ rhoExt q.1.1))) ↔
           ¬ (q.1.2 = 0 ∧ (q.1.1 ≤ -1 ∨ (1 ≤ q.1.1 ∧ q.1.1 ≤ 3)))
    have hx : x.1 ≤ rhoExt q.1.1 := by linarith [six_le_rhoExt q.1.1, x.2.2]
    simp [hx]
  · rfl
  · change (1 < q.1.1 ∧ q.1.1 < 3 ∧ x.1 < rhoExt q.1.1) ↔ (1 < q.1.1 ∧ q.1.1 < 3)
    have hx : x.1 < rhoExt q.1.1 := by linarith [six_le_rhoExt q.1.1, x.2.2]
    simp [hx]

lemma rightOverlap_g (x : {x : ℝ // 5 < x ∧ x < 6}) (q : P3) (i j : Fin 3) :
    RightCocycle.g i j (rightOverlapHomeo (x, q)).1 = P3Cocycle.g i j q := by
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def rightSlice :
    {e : RightCov // (RightCocycle.proj e).1 ∈ LMSet} ≃ₜ {x : ℝ // 5 < x ∧ x < 6} × P3Cov :=
  cocycleSliceHomeo RightCocycle {p : RightSet | p.1 ∈ LMSet}
    ⟨11 / 2, by norm_num, by norm_num⟩ rightOverlapHomeo rightOverlap_U rightOverlap_g

section Part3b

variable (R3lift : P3Cov ≃ₜ P3Cov)
variable (pi3_R3lift : ∀ e, pi3 (R3lift e) = R3piHomeo (pi3 e))

noncomputable def lmToRightOverlap :
    {e : LMGlue.Total // (LMGlue.proj e).1 ∈ RightSet} ≃ₜ
      {e : RightCov // (RightCocycle.proj e).1 ∈ LMSet} :=
  let e1 : {e : LMGlue.Total // (LMGlue.proj e).1 ∈ RightSet} ≃ₜ {x : ℝ // 5 < x ∧ x < 6} × P3Cov :=
    { toFun := fun z ↦
        have hmid : LMGlue.proj z.1 ∈ MidSet := by
          have : (5 : ℝ) < (LMGlue.proj z.1).1.1.1 := z.2; show 0 < (LMGlue.proj z.1).1.1.1; linarith
        let m := LMGlue.homeomorph₂.symm ⟨z.1, hmid⟩
        have hm5 : 5 < m.1.1 := by
          have hp := congr_arg (fun w : LMGlue.proj ⁻¹' MidSet ↦ (LMGlue.proj w.1).1.1.1)
            (LMGlue.homeomorph₂.apply_symm_apply ⟨z.1, hmid⟩)
          change m.1.1 = (LMGlue.proj z.1).1.1.1 at hp
          rw [hp]; exact z.2
        (⟨m.1.1, hm5, m.1.2.2⟩, m.2)
      invFun := fun y ↦
        ⟨LMGlue.inr (⟨y.1.1, by linarith [y.1.2.1], y.1.2.2⟩, y.2), y.1.2.1⟩
      left_inv := fun z ↦ by
        apply Subtype.ext; dsimp only
        have hmid : LMGlue.proj z.1 ∈ MidSet := by
          have : (5 : ℝ) < (LMGlue.proj z.1).1.1.1 := z.2; show 0 < (LMGlue.proj z.1).1.1.1; linarith
        exact congr_arg Subtype.val (LMGlue.homeomorph₂.apply_symm_apply ⟨z.1, hmid⟩)
      right_inv := fun y ↦ by
        dsimp only
        have hsymm : LMGlue.homeomorph₂.symm ⟨LMGlue.inr (⟨y.1.1, by linarith [y.1.2.1], y.1.2.2⟩, y.2), by
            show 0 < y.1.1; linarith [y.1.2.1]⟩ = (⟨y.1.1, by linarith [y.1.2.1], y.1.2.2⟩, y.2) :=
          LMGlue.homeomorph₂.symm_apply_apply _
        refine Prod.ext (Subtype.ext (congr_arg (fun w : MidCov ↦ w.1.1) hsymm))
          (congr_arg (fun w : MidCov ↦ w.2) hsymm)
      continuous_toFun := by
        have hm : Continuous (fun z : {e : LMGlue.Total // (LMGlue.proj e).1 ∈ RightSet} ↦
            LMGlue.homeomorph₂.symm ⟨z.1, by
              have : (5 : ℝ) < (LMGlue.proj z.1).1.1.1 := z.2; show 0 < (LMGlue.proj z.1).1.1.1; linarith⟩) :=
          LMGlue.homeomorph₂.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
        exact (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp hm)) _).prodMk
          (continuous_snd.comp hm)
      continuous_invFun := Continuous.subtype_mk
        (LMGlue.continuous_inr.comp
          ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd)) _ }
  let e2 : {x : ℝ // 5 < x ∧ x < 6} × P3Cov ≃ₜ {x : ℝ // 5 < x ∧ x < 6} × P3Cov :=
    (Homeomorph.refl _).prodCongr R3lift
  (e1.trans e2).trans rightSlice.symm

noncomputable def KnotGlue : GlueData KCompl LMGlue.Total RightCov where
  U₁ := LMSet
  U₂ := RightSet
  isOpen_U₁ := isOpen_LMSet
  isOpen_U₂ := isOpen_RightSet
  cover := fun p ↦ by
    by_cases h : p.1.1 < 6
    · exact Or.inl h
    · exact Or.inr (by show 5 < p.1.1; linarith)
  p₁ := LMGlue.proj
  p₂ := RightCocycle.proj
  cov₁ := LMGlue.isCoveringMap
  cov₂ := RightCocycle.isCoveringMap
  ψ := lmToRightOverlap R3lift
  ψ_proj := fun ⟨e, he5⟩ ↦ by
    have hmid : LMGlue.proj e ∈ MidSet := by
      have : (5 : ℝ) < (LMGlue.proj e).1.1.1 := he5; show 0 < (LMGlue.proj e).1.1.1; linarith
    let m := LMGlue.homeomorph₂.symm ⟨e, hmid⟩
    have he_eq : e = LMGlue.inr m :=
      (congr_arg Subtype.val (LMGlue.homeomorph₂.apply_symm_apply ⟨e, hmid⟩)).symm
    have hproj_e : (LMGlue.proj e).1 = (pMid m).1.1 := by rw [he_eq]; rfl
    have hm5 : 5 < m.1.1 := by
      have : (5 : ℝ) < (LMGlue.proj e).1.1.1 := he5
      rw [hproj_e] at this; exact this
    have hstep : lmToRightOverlap R3lift ⟨e, he5⟩ =
        rightSlice.symm (⟨m.1.1, hm5, m.1.2.2⟩, R3lift m.2) := rfl
    rw [hstep, hproj_e]
    have h1 := cocycleSliceHomeo_symm_proj RightCocycle {p : RightSet | p.1 ∈ LMSet}
      ⟨11 / 2, by norm_num, by norm_num⟩ rightOverlapHomeo rightOverlap_U rightOverlap_g
      (⟨m.1.1, hm5, m.1.2.2⟩, R3lift m.2)
    have h1_val : (RightCocycle.proj (rightSlice.symm (⟨m.1.1, hm5, m.1.2.2⟩, R3lift m.2)).1).1.1 =
        (m.1.1, (pi3 (R3lift m.2)).1.1, (pi3 (R3lift m.2)).1.2) :=
      congr_arg (fun p : RightSet ↦ p.1.1) h1
    apply Subtype.ext
    rw [h1_val, pi3_R3lift m.2]
    change (m.1.1, (R3piHomeo (pi3 m.2)).1.1, (R3piHomeo (pi3 m.2)).1.2) =
      (m.1.1, Rtwist (theta m.1.1) (pi3 m.2).1)
    rw [theta_of_five_le (le_of_lt hm5)]; rfl

abbrev KnotCov := (KnotGlue R3lift pi3_R3lift).Total
noncomputable def pKnot : KnotCov R3lift pi3_R3lift → KCompl :=
  (KnotGlue R3lift pi3_R3lift).proj

lemma covKnot : IsCoveringMap (pKnot R3lift pi3_R3lift) :=
  (KnotGlue R3lift pi3_R3lift).isCoveringMap

-- Direct continuous injective embedding of P3Cov into KnotCov at x = 1/2!
noncomputable def embP3 (e : P3Cov) : KnotCov R3lift pi3_R3lift :=
  (KnotGlue R3lift pi3_R3lift).inl (LMGlue.inr (⟨1 / 2, by norm_num, by norm_num⟩, e))

lemma continuous_embP3 : Continuous (embP3 R3lift pi3_R3lift) :=
  (KnotGlue R3lift pi3_R3lift).continuous_inl.comp
    (LMGlue.continuous_inr.comp (continuous_const.prodMk continuous_id))

lemma embP3_injective : Function.Injective (embP3 R3lift pi3_R3lift) := fun _ _ hab ↦
  congr_arg Prod.snd (LMGlue.inr_injective ((KnotGlue R3lift pi3_R3lift).inl_injective hab))

noncomputable def sliceBase (q : P3) : KCompl :=
  (MidHomeo (⟨1 / 2, by norm_num, by norm_num⟩, q)).1.1

lemma continuous_sliceBase : Continuous sliceBase :=
  continuous_subtype_val.comp (continuous_subtype_val.comp
    (MidHomeo.continuous.comp (continuous_const.prodMk continuous_id)))

def q₀ : P3 := ⟨(0, 1), ⟨fun h ↦ by linarith [congr_arg Prod.snd h],
  fun h ↦ by linarith [congr_arg Prod.snd h], fun h ↦ by linarith [congr_arg Prod.snd h]⟩⟩
lemma q₀_mem_U0 : q₀ ∈ P3U 0 := fun ⟨hz, _⟩ ↦ by change (1 : ℝ) = 0 at hz; norm_num at hz

-- Loop A: (0,1) → (-2,1) → (-2,-1) → (0,-1) → (0,1)
noncomputable def rectARaw (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 4 then (-8 * t, 1)
  else if t ≤ 1 / 2 then (-2, 3 - 8 * t)
  else if t ≤ 3 / 4 then (-6 + 8 * t, -1)
  else (0, -7 + 8 * t)

lemma continuous_rectARaw : Continuous rectARaw := by
  unfold rectARaw
  refine Continuous.if_le ((continuous_const.mul continuous_id).prodMk continuous_const) ?_
    continuous_id continuous_const (by intro t ht; rw [ht]; norm_num)
  refine Continuous.if_le (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))) ?_
    continuous_id continuous_const (by intro t ht; rw [ht]; norm_num)
  exact Continuous.if_le ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)
    (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
    continuous_id continuous_const (by intro t ht; rw [ht]; norm_num)

lemma rectARaw_inP3 (t : ℝ) : inP3 (rectARaw t) := by
  unfold rectARaw; split_ifs with h1 h2 h3
  · refine ⟨fun h ↦ by linarith [congr_arg Prod.snd h],
      fun h ↦ by linarith [congr_arg Prod.snd h], fun h ↦ by linarith [congr_arg Prod.snd h]⟩
  · refine ⟨fun h ↦ by linarith [congr_arg Prod.fst h],
      fun h ↦ by linarith [congr_arg Prod.fst h], fun h ↦ by linarith [congr_arg Prod.fst h]⟩
  · refine ⟨fun h ↦ by linarith [congr_arg Prod.snd h],
      fun h ↦ by linarith [congr_arg Prod.snd h], fun h ↦ by linarith [congr_arg Prod.snd h]⟩
  · refine ⟨fun h ↦ by linarith [congr_arg Prod.fst h],
      fun h ↦ by linarith [congr_arg Prod.fst h], fun h ↦ by linarith [congr_arg Prod.fst h]⟩

noncomputable def loopA2D : Path q₀ q₀ where
  toFun t := ⟨rectARaw t, rectARaw_inP3 t⟩
  continuous_toFun := Continuous.subtype_mk (continuous_rectARaw.comp continuous_subtype_val) _
  source' := Subtype.ext (by unfold rectARaw; simp [q₀])
  target' := Subtype.ext (by unfold rectARaw; norm_num [q₀])

-- Loop B: (0,1) → (2,1) → (2,-1) → (0,-1) → (0,1)
noncomputable def rectBRaw (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 4 then (8 * t, 1)
  else if t ≤ 1 / 2 then (2, 3 - 8 * t)
  else if t ≤ 3 / 4 then (6 - 8 * t, -1)
  else (0, -7 + 8 * t)

lemma continuous_rectBRaw : Continuous rectBRaw := by
  unfold rectBRaw
  refine Continuous.if_le ((continuous_const.mul continuous_id).prodMk continuous_const) ?_
    continuous_id continuous_const (by intro t ht; rw [ht]; norm_num)
  refine Continuous.if_le (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))) ?_
    continuous_id continuous_const (by intro t ht; rw [ht]; norm_num)
  exact Continuous.if_le ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const)
    (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
    continuous_id continuous_const (by intro t ht; rw [ht]; norm_num)

lemma rectBRaw_inP3 (t : ℝ) : inP3 (rectBRaw t) := by
  unfold rectBRaw; split_ifs with h1 h2 h3
  · refine ⟨fun h ↦ by linarith [congr_arg Prod.snd h],
      fun h ↦ by linarith [congr_arg Prod.snd h], fun h ↦ by linarith [congr_arg Prod.snd h]⟩
  · refine ⟨fun h ↦ by linarith [congr_arg Prod.fst h],
      fun h ↦ by linarith [congr_arg Prod.fst h], fun h ↦ by linarith [congr_arg Prod.fst h]⟩
  · refine ⟨fun h ↦ by linarith [congr_arg Prod.snd h],
      fun h ↦ by linarith [congr_arg Prod.snd h], fun h ↦ by linarith [congr_arg Prod.snd h]⟩
  · refine ⟨fun h ↦ by linarith [congr_arg Prod.fst h],
      fun h ↦ by linarith [congr_arg Prod.fst h], fun h ↦ by linarith [congr_arg Prod.fst h]⟩

noncomputable def loopB2D : Path q₀ q₀ where
  toFun t := ⟨rectBRaw t, rectBRaw_inP3 t⟩
  continuous_toFun := Continuous.subtype_mk (continuous_rectBRaw.comp continuous_subtype_val) _
  source' := Subtype.ext (by unfold rectBRaw; simp [q₀])
  target' := Subtype.ext (by unfold rectBRaw; norm_num [q₀])

-- Explicit 3-piece lift of loopA2D in P3Cov from sheet c to tau0 c
lemma loopA2D_lift_exists (c : Fin 3) :
    ∃ Γ : Path (P3Cocycle.mkPt 0 ⟨q₀, q₀_mem_U0⟩ c) (P3Cocycle.mkPt 0 ⟨q₀, q₀_mem_U0⟩ (tau0 c)),
      ∀ t : I, pi3 (Γ t) = loopA2D t := by
  have hU0_1 : ∀ t : I, (t : ℝ) ≤ 1 / 4 → loopA2D t ∈ P3U 0 := by
    intro t ht ⟨hz, _⟩; change (rectARaw t).2 = 0 at hz; unfold rectARaw at hz; rw [if_pos ht] at hz; norm_num at hz
  have hU1_2 : ∀ t : I, 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 1 / 2 → loopA2D t ∈ P3U 1 := by
    intro t ht1 ht2; change (rectARaw t).1 < -1; unfold rectARaw
    by_cases h : (t : ℝ) ≤ 1 / 4
    · rw [if_pos h]; dsimp; linarith
    · rw [if_neg h, if_pos ht2]; norm_num
  have hU0_3 : ∀ t : I, 1 / 2 ≤ (t : ℝ) → loopA2D t ∈ P3U 0 := by
    intro t ht ⟨hz, hy⟩
    change (rectARaw t).2 = 0 at hz
    change (rectARaw t).1 ≤ -1 ∨ (1 ≤ (rectARaw t).1 ∧ (rectARaw t).1 ≤ 3) at hy
    unfold rectARaw at hz hy
    rw [if_neg (by linarith : ¬ (t : ℝ) ≤ 1 / 4)] at hz hy
    by_cases h2 : (t : ℝ) ≤ 1 / 2
    · rw [if_pos h2] at hz; dsimp at hz; linarith
    · rw [if_neg h2] at hz hy
      by_cases h3 : (t : ℝ) ≤ 3 / 4
      · rw [if_pos h3] at hz; norm_num at hz
      · rw [if_neg h3] at hy; dsimp at hy; rcases hy with h | ⟨h, _⟩ <;> linarith
  let Γfun : I → P3Cov := fun t ↦
    if h1 : (t : ℝ) ≤ 1 / 4 then P3Cocycle.mkPt 0 ⟨loopA2D t, hU0_1 t h1⟩ c
    else if h2 : (t : ℝ) ≤ 1 / 2 then P3Cocycle.mkPt 1 ⟨loopA2D t, hU1_2 t (by linarith) h2⟩ c
    else P3Cocycle.mkPt 0 ⟨loopA2D t, hU0_3 t (by linarith)⟩ (tau0 c)
  have hcont_on : ∀ (S : Set I) (i : Fin 3) (c' : Fin 3)
      (hmem : ∀ t ∈ S, loopA2D t ∈ P3Cocycle.U i)
      (_heq : ∀ t (ht : t ∈ S), Γfun t = P3Cocycle.mkPt i ⟨loopA2D t, hmem t ht⟩ c'),
      ContinuousOn Γfun S := by
    intro S i c' hmem heq
    have h1 : Continuous (fun t : S ↦ P3Cocycle.mkPt i ⟨loopA2D t.1, hmem t.1 t.2⟩ c') :=
      (P3Cocycle.continuous_mkPt i).comp
        ((Continuous.subtype_mk (loopA2D.continuous.comp continuous_subtype_val) _).prodMk continuous_const)
    rw [continuousOn_iff_continuous_domRestrict]
    exact h1.congr fun t ↦ (heq t.1 t.2).symm
  have h1 : ContinuousOn Γfun {t : I | (t : ℝ) ≤ 1 / 4} :=
    hcont_on _ 0 c (fun t ht ↦ hU0_1 t ht) (fun t ht ↦ by dsimp [Γfun]; rw [dif_pos (show (t : ℝ) ≤ 1 / 4 from ht)])
  have h2 : ContinuousOn Γfun {t : I | 1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2} :=
    hcont_on _ 1 c (fun t ht ↦ hU1_2 t ht.1 ht.2) fun t ht ↦ by
      dsimp [Γfun]
      by_cases h1' : (t : ℝ) ≤ 1 / 4
      · rw [dif_pos h1']; apply Quotient.sound; refine ⟨rfl, ?_⟩
        have hz : 0 < (loopA2D t).1.2 := by change 0 < (rectARaw t).2; unfold rectARaw; rw [if_pos h1']; norm_num
        simp [P3Cocycle, P3g, hz]
      · rw [dif_neg h1', dif_pos ht.2]
  have h3 : ContinuousOn Γfun {t : I | 1 / 2 ≤ (t : ℝ)} :=
    hcont_on _ 0 (tau0 c) (fun t ht ↦ hU0_3 t ht) fun t ht ↦ by
      have ht' : 1 / 2 ≤ (t : ℝ) := ht
      dsimp [Γfun]; rw [dif_neg (by linarith : ¬ (t : ℝ) ≤ 1 / 4)]
      by_cases h2' : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos h2']; apply Quotient.sound; refine ⟨rfl, ?_⟩
        have hz : ¬ 0 < (loopA2D t).1.2 := by
          change ¬ 0 < (rectARaw t).2; unfold rectARaw
          rw [if_neg (by linarith : ¬ (t : ℝ) ≤ 1 / 4), if_pos h2']; dsimp; linarith
        simp [P3Cocycle, P3g, hz]
      · rw [dif_neg h2']
  have hc1 : IsClosed {t : I | (t : ℝ) ≤ 1 / 4} := isClosed_le continuous_subtype_val continuous_const
  have hc2 : IsClosed {t : I | 1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2} :=
    (isClosed_le continuous_const continuous_subtype_val).inter (isClosed_le continuous_subtype_val continuous_const)
  have hc3 : IsClosed {t : I | 1 / 2 ≤ (t : ℝ)} := isClosed_le continuous_const continuous_subtype_val
  have hcont : Continuous Γfun := by
    rw [← continuousOn_univ]
    refine ((h1.union_of_isClosed h2 hc1 hc2).union_of_isClosed h3 (hc1.union hc2) hc3).mono fun t _ ↦ ?_
    change (((t : ℝ) ≤ 1 / 4 ∨ (1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2)) ∨ 1 / 2 ≤ (t : ℝ))
    by_cases a1 : (t : ℝ) ≤ 1 / 4
    · exact Or.inl (Or.inl a1)
    by_cases a2 : (t : ℝ) ≤ 1 / 2
    · exact Or.inl (Or.inr ⟨by linarith, a2⟩)
    exact Or.inr (by linarith)
  refine ⟨{
    toFun := Γfun
    continuous_toFun := hcont
    source' := by
      dsimp [Γfun]; rw [dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      apply Quotient.sound; refine ⟨loopA2D.source, by simp [P3Cocycle, P3g]⟩
    target' := by
      dsimp [Γfun]
      rw [dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 4), dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      apply Quotient.sound; refine ⟨loopA2D.target, by simp [P3Cocycle, P3g]⟩ }, ?_⟩
  intro t; change pi3 (Γfun t) = loopA2D t; dsimp [Γfun]; split_ifs <;> rfl

-- Explicit 3-piece lift of loopB2D in P3Cov from sheet c to tau2 c
lemma loopB2D_lift_exists (c : Fin 3) :
    ∃ Γ : Path (P3Cocycle.mkPt 0 ⟨q₀, q₀_mem_U0⟩ c) (P3Cocycle.mkPt 0 ⟨q₀, q₀_mem_U0⟩ (tau2 c)),
      ∀ t : I, pi3 (Γ t) = loopB2D t := by
  have hU0_1 : ∀ t : I, (t : ℝ) ≤ 1 / 4 → loopB2D t ∈ P3U 0 := by
    intro t ht ⟨hz, _⟩; change (rectBRaw t).2 = 0 at hz; unfold rectBRaw at hz; rw [if_pos ht] at hz; norm_num at hz
  have hU2_2 : ∀ t : I, 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 1 / 2 → loopB2D t ∈ P3U 2 := by
    intro t ht1 ht2; change 1 < (rectBRaw t).1 ∧ (rectBRaw t).1 < 3; unfold rectBRaw
    by_cases h : (t : ℝ) ≤ 1 / 4
    · rw [if_pos h]; dsimp; constructor <;> linarith
    · rw [if_neg h, if_pos ht2]; norm_num
  have hU0_3 : ∀ t : I, 1 / 2 ≤ (t : ℝ) → loopB2D t ∈ P3U 0 := by
    intro t ht ⟨hz, hy⟩
    change (rectBRaw t).2 = 0 at hz
    change (rectBRaw t).1 ≤ -1 ∨ (1 ≤ (rectBRaw t).1 ∧ (rectBRaw t).1 ≤ 3) at hy
    unfold rectBRaw at hz hy
    rw [if_neg (by linarith : ¬ (t : ℝ) ≤ 1 / 4)] at hz hy
    by_cases h2 : (t : ℝ) ≤ 1 / 2
    · rw [if_pos h2] at hz; dsimp at hz; linarith
    · rw [if_neg h2] at hz hy
      by_cases h3 : (t : ℝ) ≤ 3 / 4
      · rw [if_pos h3] at hz; norm_num at hz
      · rw [if_neg h3] at hy; dsimp at hy; rcases hy with h | ⟨h, _⟩ <;> linarith
  let Γfun : I → P3Cov := fun t ↦
    if h1 : (t : ℝ) ≤ 1 / 4 then P3Cocycle.mkPt 0 ⟨loopB2D t, hU0_1 t h1⟩ c
    else if h2 : (t : ℝ) ≤ 1 / 2 then P3Cocycle.mkPt 2 ⟨loopB2D t, hU2_2 t (by linarith) h2⟩ c
    else P3Cocycle.mkPt 0 ⟨loopB2D t, hU0_3 t (by linarith)⟩ (tau2 c)
  have hcont_on : ∀ (S : Set I) (i : Fin 3) (c' : Fin 3)
      (hmem : ∀ t ∈ S, loopB2D t ∈ P3Cocycle.U i)
      (_heq : ∀ t (ht : t ∈ S), Γfun t = P3Cocycle.mkPt i ⟨loopB2D t, hmem t ht⟩ c'),
      ContinuousOn Γfun S := by
    intro S i c' hmem heq
    have h1 : Continuous (fun t : S ↦ P3Cocycle.mkPt i ⟨loopB2D t.1, hmem t.1 t.2⟩ c') :=
      (P3Cocycle.continuous_mkPt i).comp
        ((Continuous.subtype_mk (loopB2D.continuous.comp continuous_subtype_val) _).prodMk continuous_const)
    rw [continuousOn_iff_continuous_domRestrict]
    exact h1.congr fun t ↦ (heq t.1 t.2).symm
  have h1 : ContinuousOn Γfun {t : I | (t : ℝ) ≤ 1 / 4} :=
    hcont_on _ 0 c (fun t ht ↦ hU0_1 t ht) (fun t ht ↦ by dsimp [Γfun]; rw [dif_pos (show (t : ℝ) ≤ 1 / 4 from ht)])
  have h2 : ContinuousOn Γfun {t : I | 1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2} :=
    hcont_on _ 2 c (fun t ht ↦ hU2_2 t ht.1 ht.2) fun t ht ↦ by
      dsimp [Γfun]
      by_cases h1' : (t : ℝ) ≤ 1 / 4
      · rw [dif_pos h1']; apply Quotient.sound; refine ⟨rfl, ?_⟩
        have hz : 0 < (loopB2D t).1.2 := by change 0 < (rectBRaw t).2; unfold rectBRaw; rw [if_pos h1']; norm_num
        simp [P3Cocycle, P3g, hz]
      · rw [dif_neg h1', dif_pos ht.2]
  have h3 : ContinuousOn Γfun {t : I | 1 / 2 ≤ (t : ℝ)} :=
    hcont_on _ 0 (tau2 c) (fun t ht ↦ hU0_3 t ht) fun t ht ↦ by
      have ht' : 1 / 2 ≤ (t : ℝ) := ht
      dsimp [Γfun]; rw [dif_neg (by linarith : ¬ (t : ℝ) ≤ 1 / 4)]
      by_cases h2' : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos h2']; apply Quotient.sound; refine ⟨rfl, ?_⟩
        have hz : ¬ 0 < (loopB2D t).1.2 := by
          change ¬ 0 < (rectBRaw t).2; unfold rectBRaw
          rw [if_neg (by linarith : ¬ (t : ℝ) ≤ 1 / 4), if_pos h2']; dsimp; linarith
        simp [P3Cocycle, P3g, hz]
      · rw [dif_neg h2']
  have hc1 : IsClosed {t : I | (t : ℝ) ≤ 1 / 4} := isClosed_le continuous_subtype_val continuous_const
  have hc2 : IsClosed {t : I | 1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2} :=
    (isClosed_le continuous_const continuous_subtype_val).inter (isClosed_le continuous_subtype_val continuous_const)
  have hc3 : IsClosed {t : I | 1 / 2 ≤ (t : ℝ)} := isClosed_le continuous_const continuous_subtype_val
  have hcont : Continuous Γfun := by
    rw [← continuousOn_univ]
    refine ((h1.union_of_isClosed h2 hc1 hc2).union_of_isClosed h3 (hc1.union hc2) hc3).mono fun t _ ↦ ?_
    change (((t : ℝ) ≤ 1 / 4 ∨ (1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2)) ∨ 1 / 2 ≤ (t : ℝ))
    by_cases a1 : (t : ℝ) ≤ 1 / 4
    · exact Or.inl (Or.inl a1)
    by_cases a2 : (t : ℝ) ≤ 1 / 2
    · exact Or.inl (Or.inr ⟨by linarith, a2⟩)
    exact Or.inr (by linarith)
  refine ⟨{
    toFun := Γfun
    continuous_toFun := hcont
    source' := by
      dsimp [Γfun]; rw [dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      apply Quotient.sound; refine ⟨loopB2D.source, by simp [P3Cocycle, P3g]⟩
    target' := by
      dsimp [Γfun]
      rw [dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 4), dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      apply Quotient.sound; refine ⟨loopB2D.target, by simp [P3Cocycle, P3g]⟩ }, ?_⟩
  intro t; change pi3 (Γfun t) = loopB2D t; dsimp [Γfun]; split_ifs <;> rfl

-- Main theorem of Part 3: FundamentalGroup KCompl x₀ is NOT abelian!
noncomputable def x₀ : KCompl := sliceBase q₀

include R3lift pi3_R3lift in
lemma not_fundamentalGroup_comm_KCompl :
    ¬ ∀ a b : FundamentalGroup KCompl x₀, a * b = b * a := by
  intro hcomm
  let cov := covKnot R3lift pi3_R3lift
  let loopA : Path x₀ x₀ := loopA2D.map continuous_sliceBase
  let loopB : Path x₀ x₀ := loopB2D.map continuous_sliceBase
  let gA : FundamentalGroup KCompl x₀ := ⟦loopA⟧
  let gB : FundamentalGroup KCompl x₀ := ⟦loopB⟧
  let pt (c : Fin 3) : pKnot R3lift pi3_R3lift ⁻¹' {x₀} :=
    ⟨embP3 R3lift pi3_R3lift (P3Cocycle.mkPt 0 ⟨q₀, q₀_mem_U0⟩ c), rfl⟩
  have hmonoA : ∀ c : Fin 3, cov.monodromy gA (pt c) = pt (tau0 c) := by
    intro c
    obtain ⟨Γ, hΓ⟩ := loopA2D_lift_exists c
    let ΓK : Path (pt c).1 (pt (tau0 c)).1 := Γ.map (continuous_embP3 R3lift pi3_R3lift)
    have hmap : (Path.Homotopic.Quotient.mk ΓK).map ⟨pKnot R3lift pi3_R3lift, cov.continuous⟩ =
        (gA : Path.Homotopic.Quotient x₀ x₀) := by
      apply congr_arg Path.Homotopic.Quotient.mk
      apply Path.ext; funext t; apply Subtype.ext
      exact congr_arg (fun q ↦ (sliceBase q).1) (hΓ t)
    rw [← hmap]
    exact cov.monodromy_map (Path.Homotopic.Quotient.mk ΓK)
  have hmonoB : ∀ c : Fin 3, cov.monodromy gB (pt c) = pt (tau2 c) := by
    intro c
    obtain ⟨Γ, hΓ⟩ := loopB2D_lift_exists c
    let ΓK : Path (pt c).1 (pt (tau2 c)).1 := Γ.map (continuous_embP3 R3lift pi3_R3lift)
    have hmap : (Path.Homotopic.Quotient.mk ΓK).map ⟨pKnot R3lift pi3_R3lift, cov.continuous⟩ =
        (gB : Path.Homotopic.Quotient x₀ x₀) := by
      apply congr_arg Path.Homotopic.Quotient.mk
      apply Path.ext; funext t; apply Subtype.ext
      exact congr_arg (fun q ↦ (sliceBase q).1) (hΓ t)
    rw [← hmap]
    exact cov.monodromy_map (Path.Homotopic.Quotient.mk ΓK)
  have heq : cov.monodromyPerm x₀ (gA * gB) (pt 0) = cov.monodromyPerm x₀ (gB * gA) (pt 0) := by
    rw [hcomm gA gB]
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at heq
  change cov.monodromy gA (cov.monodromy gB (pt 0)) = cov.monodromy gB (cov.monodromy gA (pt 0)) at heq
  rw [hmonoB 0, hmonoA (tau2 0), hmonoA 0, hmonoB (tau0 0)] at heq
  have hval := congr_arg Subtype.val heq
  have hmk := embP3_injective R3lift pi3_R3lift hval
  have hmk' : ((⟨q₀, q₀_mem_U0⟩ : {q : P3 // q ∈ P3Cocycle.U 0}), tau0 (tau2 0)) =
      (⟨q₀, q₀_mem_U0⟩, tau2 (tau0 0)) := P3Cocycle.mkPt_injective 0 hmk
  have hc : tau0 (tau2 0) = tau2 (tau0 0) := congr_arg Prod.snd hmk'
  revert hc; decide

end Part3b


end CoveringProof

-- ============================================================================
-- 7. Fiber characterizations at t = 0 and t = t₁ ≠ 0, and final disproof
-- ============================================================================

lemma mem_ZSet_at_zero_iff (q : ℝ × ℝ × ℝ) :
    e4 (0, q.1, q.2.1, q.2.2) ∈ ZSet ↔ q.2.1 = -1 ∧ q.2.2 = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    have hraw : PhiRaw (e2.symm v) = (0, q.1, q.2.1, q.2.2) := e4.injective hv
    have ht : (e2.symm v).1 = 0 := by
      have := congr_arg Prod.fst hraw
      rwa [PhiRaw_fst] at this
    unfold PhiRaw at hraw
    rw [if_pos ht] at hraw
    exact ⟨(congr_arg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) hraw).symm,
      (congr_arg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) hraw).symm⟩
  · rintro ⟨hy, hz⟩
    refine ⟨e2 (0, q.1), ?_⟩
    unfold Phi
    rw [e2_symm_e2]
    unfold PhiRaw
    rw [if_pos rfl, hy, hz]

lemma mem_ZSet_at_nonzero_iff {t : ℝ} (ht : t ≠ 0) (q : ℝ × ℝ × ℝ) :
    e4 (t, q.1, q.2.1, q.2.2) ∈ ZSet ↔ (q.1 - (t ^ 2)⁻¹, q.2.1, q.2.2) ∈ Set.range gamma := by
  constructor
  · rintro ⟨v, hv⟩
    have hraw : PhiRaw (e2.symm v) = (t, q.1, q.2.1, q.2.2) := e4.injective hv
    rcases hp : e2.symm v with ⟨t', u'⟩
    rw [hp] at hraw
    have htt' : t' = t := by
      have := congr_arg Prod.fst hraw
      rwa [PhiRaw_fst] at this
    subst t'
    rw [PhiRaw_eq_gamma ht] at hraw
    refine ⟨u' - (t ^ 2)⁻¹, ?_⟩
    have h1 := congr_arg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1) hraw
    have h2 := congr_arg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) hraw
    have h3 := congr_arg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) hraw
    dsimp only at h1 h2 h3
    exact Prod.ext (by linarith) (Prod.ext h2 h3)
  · rintro ⟨s, hs⟩
    refine ⟨e2 (t, s + (t ^ 2)⁻¹), ?_⟩
    unfold Phi
    rw [e2_symm_e2, PhiRaw_eq_gamma ht, add_sub_cancel_right, hs]
    congr 1
    refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl rfl))

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_304217.main) := by
  intro hmain
  have hdiff : OMA.S_mo_304217.IsSmoothFiberBundle 4 1
      (fun p : (⟨ZSetᶜ, isClosed_ZSet.isOpen_compl⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4))) ↦ fProj p.1) :=
    hmain 4 1 2 (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 1)) fProj
      isSmoothFiberBundle_fProj ZSet isClosed_ZSet isSmoothEmbedding_ZSet isSmoothFiberBundle_fProj_ZSet
  rcases hdiff with ⟨hf_cont, hloc⟩
  obtain ⟨U, hxU, _d, F, htopF, _hT2F, _hSC2F, _hChF, _hManF, φ, hφ_proj⟩ := hloc (e1 0)
  let _ : TopologicalSpace F := htopF
  let Mopen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) := ⟨ZSetᶜ, isClosed_ZSet.isOpen_compl⟩
  let W : TopologicalSpace.Opens Mopen := ⟨(fun p : Mopen ↦ fProj p.1) ⁻¹' U, U.2.preimage hf_cont⟩
  have hfibHomeo : ∀ (t : ℝ) (ht : e1 t ∈ U),
      Nonempty ({q : ℝ × ℝ × ℝ // e4 (t, q.1, q.2.1, q.2.2) ∉ ZSet} ≃ₜ F) := by
    intro t ht
    have hmk_W : ∀ q : {q : ℝ × ℝ × ℝ // e4 (t, q.1, q.2.1, q.2.2) ∉ ZSet},
        (⟨e4 (t, q.1.1, q.1.2.1, q.1.2.2), q.2⟩ : Mopen) ∈ W := by
      intro q
      show fProj (e4 (t, q.1.1, q.1.2.1, q.1.2.2)) ∈ U
      unfold fProj; rw [e4_symm_e4]; exact ht
    have hinv_t : ∀ y : F, (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).1 = t := by
      intro y
      have hp := hφ_proj (φ.symm (⟨e1 t, ht⟩, y))
      rw [φ.apply_symm_apply] at hp
      exact e1.injective hp.symm
    have hinv_notZ : ∀ y : F,
        e4 (t, (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.1,
               (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.2.1,
               (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.2.2) ∉ ZSet := by
      intro y
      have heq : (t, (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.1,
                     (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.2.1,
                     (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.2.2) =
          e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1 :=
        Prod.ext (hinv_t y).symm rfl
      rw [heq, e4_e4_symm]
      exact (φ.symm (⟨e1 t, ht⟩, y)).1.2
    refine ⟨{
      toFun := fun q ↦ (φ ⟨⟨e4 (t, q.1.1, q.1.2.1, q.1.2.2), q.2⟩, hmk_W q⟩).2
      invFun := fun y ↦ ⟨(e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2, hinv_notZ y⟩
      left_inv := fun q ↦ by
        apply Subtype.ext
        have h1 : (φ ⟨⟨e4 (t, q.1.1, q.1.2.1, q.1.2.2), q.2⟩, hmk_W q⟩).1 = ⟨e1 t, ht⟩ := by
          apply Subtype.ext
          rw [hφ_proj]
          exact congr_arg e1 (congr_arg Prod.fst (e4_symm_e4 (t, q.1.1, q.1.2.1, q.1.2.2)))
        have hpair : (⟨e1 t, ht⟩, (φ ⟨⟨e4 (t, q.1.1, q.1.2.1, q.1.2.2), q.2⟩, hmk_W q⟩).2) =
            φ ⟨⟨e4 (t, q.1.1, q.1.2.1, q.1.2.2), q.2⟩, hmk_W q⟩ := Prod.ext h1.symm rfl
        dsimp only
        rw [hpair, φ.symm_apply_apply]
        simp
      right_inv := fun y ↦ by
        dsimp only
        have heq_w : (⟨⟨e4 (t, (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.1,
              (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.2.1,
              (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.2.2), hinv_notZ y⟩,
            hmk_W ⟨(e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2, hinv_notZ y⟩⟩ : W) =
            φ.symm (⟨e1 t, ht⟩, y) := by
          apply Subtype.ext; apply Subtype.ext; dsimp only
          have heq : (t, (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.1,
                         (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.2.1,
                         (e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1).2.2.2) =
              e4.symm (φ.symm (⟨e1 t, ht⟩, y)).1.1 := Prod.ext (hinv_t y).symm rfl
          rw [heq, e4_e4_symm]
        rw [heq_w, φ.apply_symm_apply]
      continuous_toFun :=
        continuous_snd.comp (φ.toHomeomorph.continuous.comp
          (Continuous.subtype_mk
            (Continuous.subtype_mk
              (e4.continuous.comp (continuous_const.prodMk continuous_subtype_val))
              (fun q ↦ q.2))
            hmk_W))
      continuous_invFun :=
        Continuous.subtype_mk
          (continuous_snd.comp (e4.symm.continuous.comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp
              (φ.toHomeomorph.symm.continuous.comp (continuous_const.prodMk continuous_id))))))
          hinv_notZ }⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (U.2.preimage e1.continuous) 0 hxU
  let t₁ : ℝ := ε / 2
  have ht₁_ne : t₁ ≠ 0 := by dsimp [t₁]; linarith
  have ht₁U : e1 t₁ ∈ U := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, t₁, abs_of_pos (by linarith : 0 < ε / 2)]
    linarith)
  obtain ⟨hF0⟩ := hfibHomeo 0 hxU
  obtain ⟨hF1⟩ := hfibHomeo t₁ ht₁U
  let h0Line : {q : ℝ × ℝ × ℝ // e4 (0, q.1, q.2.1, q.2.2) ∉ ZSet} ≃ₜ
      {p : ℝ × ℝ × ℝ // ¬ (p.2.1 = -1 ∧ p.2.2 = 0)} :=
    { toFun := fun q ↦ ⟨q.1, (not_congr (mem_ZSet_at_zero_iff q.1)).mp q.2⟩
      invFun := fun p ↦ ⟨p.1, (not_congr (mem_ZSet_at_zero_iff p.1)).mpr p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val
        (fun q ↦ (not_congr (mem_ZSet_at_zero_iff q.1)).mp q.2)
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val
        (fun p ↦ (not_congr (mem_ZSet_at_zero_iff p.1)).mpr p.2) }
  let hK1 : KCompl ≃ₜ {q : ℝ × ℝ × ℝ // e4 (t₁, q.1, q.2.1, q.2.2) ∉ ZSet} :=
    { toFun := fun p ↦ ⟨(p.1.1 + (t₁ ^ 2)⁻¹, p.1.2.1, p.1.2.2), by
        rw [mem_ZSet_at_nonzero_iff ht₁_ne, add_sub_cancel_right]; exact p.2⟩
      invFun := fun q ↦ ⟨(q.1.1 - (t₁ ^ 2)⁻¹, q.1.2.1, q.1.2.2),
        (not_congr (mem_ZSet_at_nonzero_iff ht₁_ne q.1)).mp q.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (by ring) (Prod.ext rfl rfl))
      right_inv := fun q ↦ Subtype.ext (Prod.ext (by ring) (Prod.ext rfl rfl))
      continuous_toFun := Continuous.subtype_mk
        (((continuous_fst.comp continuous_subtype_val).add continuous_const).prodMk
          (continuous_snd.comp continuous_subtype_val))
        (fun p ↦ by
          rw [mem_ZSet_at_nonzero_iff ht₁_ne]
          dsimp only [Function.comp_apply, Pi.add_apply]
          rw [add_sub_cancel_right]; exact p.2)
      continuous_invFun := Continuous.subtype_mk
        (((continuous_fst.comp continuous_subtype_val).sub continuous_const).prodMk
          (continuous_snd.comp continuous_subtype_val))
        (fun q ↦ (not_congr (mem_ZSet_at_nonzero_iff ht₁_ne q.1)).mp q.2) }
  let hKL : KCompl ≃ₜ {p : ℝ × ℝ × ℝ // ¬ (p.2.1 = -1 ∧ p.2.2 = 0)} :=
    ((hK1.trans hF1).trans hF0.symm).trans h0Line
  have hcomm_K : ∀ a b : FundamentalGroup KCompl x₀, a * b = b * a :=
    fundamentalGroup_comm_of_homeomorph hKL x₀ (fundamentalGroup_comm_lineComplement (hKL x₀))
  exact not_fundamentalGroup_comm_KCompl R3piLift pi3_R3piLift hcomm_K

end OMA.P_mo_304217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304217.main) :=
  OMA.P_mo_304217.disproof_aux
