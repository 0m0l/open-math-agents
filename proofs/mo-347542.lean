import OMAStatements.S_mo_347542

/-!
# Proof for mo-347542

Credit: @Andyi955

We prove both negative answers stated in `OMA.S_mo_347542.main`:
1. Topological case: the functor `V ↦ V_disc` equipping every finite-dimensional real vector space
   with the discrete topology admits no lift `TopVectBun ⥤ TopBun`.
2. Smooth case: using a transcendence basis of `ℝ` over `ℚ` and `IsAlgClosed.lift` into `ℂ`, we
   construct a discontinuous field embedding `σ : ℝ →+* ℂ` and the twisted complexification functor
   `V ↦ Hom_ℂ(Hom_ℝ(V, ℂ_σ), ℂ)` into `SmoothMan`, which admits no lift `SmoothVectBun ⥤ SmoothBun`.
-/

namespace OMA.P_mo_347542

noncomputable section

open CategoryTheory OMA.S_mo_347542
open scoped Manifold ContDiff

/-- The 1-dimensional real vector space `ℝ` in `FinVect`. -/
abbrev R1 : FinVect := FGModuleCat.of ℝ ℝ

/-- Scalar multiplication by `c : ℝ` as a morphism `R1 ⟶ R1` in `FinVect`. -/
def scaleHom (c : ℝ) : R1 ⟶ R1 :=
  FGModuleCat.ofHom (c • LinearMap.id)

/-- Canonical bijection between a fiber of the trivial line bundle `ℝ × ℝ → ℝ` and `ℝ`. -/
def lineFiberEquiv (b : ℝ) : {p : ℝ × ℝ // p.1 = b} ≃ ℝ where
  toFun p := p.1.2
  invFun v := ⟨(b, v), rfl⟩
  left_inv := fun ⟨⟨_, _⟩, ht⟩ => by cases ht; rfl
  right_inv _ := rfl

instance (b : ℝ) : AddCommGroup {p : ℝ × ℝ // p.1 = b} := (lineFiberEquiv b).addCommGroup
instance (b : ℝ) : Module ℝ {p : ℝ × ℝ // p.1 = b} := (lineFiberEquiv b).module ℝ
instance (b : ℝ) : Module.Finite ℝ {p : ℝ × ℝ // p.1 = b} :=
  Module.Finite.equiv ((lineFiberEquiv b).linearEquiv ℝ).symm

/-! ### Part 1: Topological case -/

/-- The functor equipping every finite-dimensional real vector space with the discrete topology. -/
def discreteFunctor : FinVect ⥤ TopCat.{0} where
  obj V := @TopCat.of V ⊥
  map {V W} T :=
    letI : TopologicalSpace V := ⊥
    letI : TopologicalSpace W := ⊥
    letI : DiscreteTopology V := ⟨rfl⟩
    TopCat.ofHom ⟨T.hom.hom, continuous_of_discreteTopology⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The trivial real line bundle `ℝ × ℝ → ℝ` as an object of `TopVectBun`. -/
abbrev trivialTopLineBun : TopVectBun where
  base := ℝ
  total := ℝ × ℝ
  baseTop := inferInstance
  totalTop := inferInstance
  proj := Prod.fst
  continuous_proj := continuous_fst
  fiberAdd := fun _ => inferInstance
  fiberMod := fun _ => inferInstance
  fiberFin := fun _ => inferInstance
  locallyTrivial := fun _ =>
    ⟨Set.univ, 1, isOpen_univ, trivial,
      { toFun := fun p => (⟨p.1.1, trivial⟩, fun _ => p.1.2)
        invFun := fun q => ⟨(q.1.1, q.2 0), trivial⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, v⟩ => by
          refine Prod.ext rfl (funext fun i => ?_)
          fin_cases i
          rfl
        continuous_toFun :=
          (continuous_fst.comp continuous_subtype_val).subtype_mk _ |>.prodMk
            (continuous_pi fun _ => continuous_snd.comp continuous_subtype_val)
        continuous_invFun :=
          ((continuous_subtype_val.comp continuous_fst).prodMk
            ((continuous_apply 0).comp continuous_snd)).subtype_mk _ },
      fun _ => rfl,
      fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩

/-- Identification of `R1` with the fiber of `trivialTopLineBun` over `t`. -/
def topFiberIso (t : ℝ) : R1 ⟶ trivialTopLineBun.fiberObj t :=
  FGModuleCat.ofHom
    { toFun := fun v => ⟨(t, v), rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Inverse identification of the fiber of `trivialTopLineBun` over `t` with `R1`. -/
def topFiberIsoInv (t : ℝ) : trivialTopLineBun.fiberObj t ⟶ R1 :=
  FGModuleCat.ofHom
    { toFun := fun p => p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma topFiberIsoInv_comp_topFiberIso (t : ℝ) :
    topFiberIsoInv t ≫ topFiberIso t = 𝟙 (trivialTopLineBun.fiberObj t) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  rcases p with ⟨⟨t', v⟩, ht⟩
  cases ht
  rfl

/-- Fiber inclusion `ofFinVect R1 ⟶ trivialTopLineBun` over `t : ℝ`. -/
def topIncl (t : ℝ) : TopVectBun.ofFinVect.obj R1 ⟶ trivialTopLineBun :=
  TopVectBun.ofFinVect.map (topFiberIso t) ≫ trivialTopLineBun.fiberIncl t

/-- Projection `trivialTopLineBun ⟶ ofFinVect R1` sending `(t, v) ↦ v`. -/
def topPr2 : trivialTopLineBun ⟶ TopVectBun.ofFinVect.obj R1 :=
  let b1 : (TopVectBun.ofFinVectObj R1).base := ()
  TopVectBunHom.mk
    (E₁ := trivialTopLineBun)
    (E₂ := TopVectBun.ofFinVectObj R1)
    Prod.snd
    (fun _ => b1)
    (continuous_induced_rng.mpr
      ((Module.finBasis ℝ R1).equivFun.toLinearMap.continuous_of_finiteDimensional.comp
        continuous_snd))
    continuous_const
    (fun _ => rfl)
    (fun _ =>
      ⟨{ toFun := fun p => ⟨p.1.2, rfl⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl },
       fun _ => rfl⟩)

/-- The vector bundle automorphism `(t, v) ↦ (t, exp t * v)` of `trivialTopLineBun`. -/
def topExpAut : trivialTopLineBun ⟶ trivialTopLineBun :=
  TopVectBunHom.mk
    (E₁ := trivialTopLineBun)
    (E₂ := trivialTopLineBun)
    (fun p => (p.1, Real.exp p.1 * p.2))
    id
    (continuous_fst.prodMk ((Real.continuous_exp.comp continuous_fst).mul continuous_snd))
    continuous_id
    (fun _ => rfl)
    (fun b =>
      ⟨{ toFun := fun p => ⟨(p.1.1, Real.exp p.1.1 * p.1.2), p.2⟩
         map_add' := fun x y => by
           apply Subtype.ext
           have hx : x.1.1 = b := x.2
           have hy : y.1.1 = b := y.2
           change (b, Real.exp b * (x.1.2 + y.1.2)) =
             (b, Real.exp x.1.1 * x.1.2 + Real.exp y.1.1 * y.1.2)
           rw [hx, hy, mul_add]
         map_smul' := fun c x => by
           apply Subtype.ext
           have hx : x.1.1 = b := x.2
           change (b, Real.exp b * (c * x.1.2)) = (b, c * (Real.exp x.1.1 * x.1.2))
           rw [hx]
           congr 1
           ring },
       fun _ => rfl⟩)

lemma topIncl_comp_topPr2 (t : ℝ) : topIncl t ≫ topPr2 = 𝟙 (TopVectBun.ofFinVect.obj R1) := by
  change TopVectBunHom.mk _ _ _ _ _ _ = TopVectBunHom.mk _ _ _ _ _ _
  congr 1

lemma topIncl_comp_topExpAut_comp_topPr2 (t : ℝ) :
    topIncl t ≫ topExpAut ≫ topPr2 = TopVectBun.ofFinVect.map (scaleHom (Real.exp t)) := by
  change TopVectBunHom.mk _ _ _ _ _ _ = TopVectBunHom.mk _ _ _ _ _ _
  congr 1

theorem no_top_lift :
    ¬ ∀ F : FinVect ⥤ TopCat.{0}, ∃ Ftilde : TopVectBun ⥤ TopBun, IsTopLift F Ftilde := by
  intro hall
  obtain ⟨Ftilde, baseEquiv, ptEquiv, hbase, hpt, hsurj⟩ := hall discreteFunctor
  let b0 : (Ftilde.obj trivialTopLineBun).base := (baseEquiv trivialTopLineBun).symm 0
  obtain ⟨U, F', hF'top, hUopen, hb0U, e, he_proj⟩ :=
    (Ftilde.obj trivialTopLineBun).locallyTrivial b0
  let _ : TopologicalSpace F' := hF'top
  let V : Set ℝ := (baseEquiv trivialTopLineBun).symm ⁻¹' U
  have hVopen : IsOpen V := hUopen.preimage (baseEquiv trivialTopLineBun).symm.continuous
  have h0V : (0 : ℝ) ∈ V := hb0U
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hVopen 0 h0V
  have hIooSub : Set.Ioo (-ε) ε ⊆ V := by
    intro t ht
    apply hεsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have h0Ioo : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hεpos, hεpos⟩
  let x0 : discreteFunctor.obj R1 := (1 : ℝ)
  let w0 : (Ftilde.obj trivialTopLineBun).total :=
    TopBunHom.toFun (Ftilde.map (topIncl 0)) (ptEquiv R1 x0)
  have hw0_proj : (Ftilde.obj trivialTopLineBun).proj w0 = b0 := by
    apply (baseEquiv trivialTopLineBun).injective
    have h1 := (Ftilde.map (topIncl 0)).comm (ptEquiv R1 x0)
    have h2 := hbase (topIncl 0) ((Ftilde.obj (TopVectBun.ofFinVect.obj R1)).proj (ptEquiv R1 x0))
    calc baseEquiv trivialTopLineBun ((Ftilde.obj trivialTopLineBun).proj w0)
        = baseEquiv trivialTopLineBun (TopBunHom.baseFun (Ftilde.map (topIncl 0))
            ((Ftilde.obj (TopVectBun.ofFinVect.obj R1)).proj (ptEquiv R1 x0))) := by
          rw [h1]
      _ = TopVectBunHom.baseFun (topIncl 0)
            (baseEquiv (TopVectBun.ofFinVect.obj R1)
              ((Ftilde.obj (TopVectBun.ofFinVect.obj R1)).proj (ptEquiv R1 x0))) := h2
      _ = 0 := rfl
      _ = baseEquiv trivialTopLineBun b0 :=
          ((baseEquiv trivialTopLineBun).apply_symm_apply 0).symm
  have hw0U : w0 ∈ (Ftilde.obj trivialTopLineBun).proj ⁻¹' U := by
    change (Ftilde.obj trivialTopLineBun).proj w0 ∈ U
    rw [hw0_proj]
    exact hb0U
  let y0 : F' := (e ⟨w0, hw0U⟩).2
  let s : Set.Ioo (-ε) ε → (Ftilde.obj trivialTopLineBun).total := fun t =>
    (e.symm (⟨(baseEquiv trivialTopLineBun).symm t.1, hIooSub t.2⟩, y0)).1
  have hs_cont : Continuous s :=
    continuous_subtype_val.comp
      (e.symm.continuous.comp
        (((baseEquiv trivialTopLineBun).symm.continuous.comp continuous_subtype_val).subtype_mk _
          |>.prodMk continuous_const))
  have hs_proj : ∀ t : Set.Ioo (-ε) ε,
      baseEquiv trivialTopLineBun ((Ftilde.obj trivialTopLineBun).proj (s t)) = t.1 := by
    intro t
    have h1 := he_proj (e.symm (⟨(baseEquiv trivialTopLineBun).symm t.1, hIooSub t.2⟩, y0))
    rw [e.apply_symm_apply] at h1
    change baseEquiv trivialTopLineBun
      ((Ftilde.obj trivialTopLineBun).proj
        (e.symm (⟨(baseEquiv trivialTopLineBun).symm t.1, hIooSub t.2⟩, y0)).1) = t.1
    rw [← h1]
    exact (baseEquiv trivialTopLineBun).apply_symm_apply t.1
  have hs_zero : s ⟨0, h0Ioo⟩ = w0 := by
    change (e.symm (⟨b0, hb0U⟩, y0)).1 = w0
    have hpair : (⟨b0, hb0U⟩, y0) = e ⟨w0, hw0U⟩ := by
      refine Prod.ext (Subtype.ext ?_) rfl
      exact ((he_proj ⟨w0, hw0U⟩).trans hw0_proj).symm
    rw [hpair, e.symm_apply_apply]
  let x : Set.Ioo (-ε) ε → discreteFunctor.obj R1 := fun t =>
    (ptEquiv R1).symm (TopBunHom.toFun (Ftilde.map topPr2) (s t))
  let z : Set.Ioo (-ε) ε → discreteFunctor.obj R1 := fun t =>
    (ptEquiv R1).symm (TopBunHom.toFun (Ftilde.map topPr2)
      (TopBunHom.toFun (Ftilde.map topExpAut) (s t)))
  have hx_cont : Continuous x :=
    (ptEquiv R1).symm.continuous.comp ((Ftilde.map topPr2).continuous_toFun.comp hs_cont)
  have hz_cont : Continuous z :=
    (ptEquiv R1).symm.continuous.comp
      ((Ftilde.map topPr2).continuous_toFun.comp
        ((Ftilde.map topExpAut).continuous_toFun.comp hs_cont))
  have hdisc : DiscreteTopology (discreteFunctor.obj R1) := ⟨rfl⟩
  have hconn : PreconnectedSpace (Set.Ioo (-ε) ε) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have hconst_of_cont : ∀ (f : Set.Ioo (-ε) ε → discreteFunctor.obj R1), Continuous f →
      ∀ t : Set.Ioo (-ε) ε, f t = f ⟨0, h0Ioo⟩ := by
    intro f hf
    have hcl : IsClopen (f ⁻¹' {f ⟨0, h0Ioo⟩}) :=
      ⟨(isClosed_discrete _).preimage hf, (isOpen_discrete _).preimage hf⟩
    have hne : (f ⁻¹' {f ⟨0, h0Ioo⟩}).Nonempty := ⟨⟨0, h0Ioo⟩, rfl⟩
    have huniv := (isClopen_iff.mp hcl).resolve_left hne.ne_empty
    intro t
    exact Set.mem_singleton_iff.mp (Set.eq_univ_iff_forall.mp huniv t)
  have hx_zero : x ⟨0, h0Ioo⟩ = x0 := by
    change (ptEquiv R1).symm (TopBunHom.toFun (Ftilde.map topPr2) (s ⟨0, h0Ioo⟩)) = x0
    rw [hs_zero]
    have hcomp : TopBunHom.toFun (Ftilde.map topPr2)
        (TopBunHom.toFun (Ftilde.map (topIncl 0)) (ptEquiv R1 x0)) = ptEquiv R1 x0 := by
      change TopBunHom.toFun (Ftilde.map (topIncl 0) ≫ Ftilde.map topPr2) (ptEquiv R1 x0) = _
      rw [← Ftilde.map_comp, topIncl_comp_topPr2, Ftilde.map_id]
      rfl
    rw [hcomp, (ptEquiv R1).symm_apply_apply]
  have hx_const : ∀ t : Set.Ioo (-ε) ε, x t = x0 := fun t =>
    (hconst_of_cont x hx_cont t).trans hx_zero
  have hz_eq : ∀ t : Set.Ioo (-ε) ε, (z t : ℝ) = Real.exp t.1 := by
    intro t
    obtain ⟨u', hu'⟩ := hsurj trivialTopLineBun t.1 (s t) (hs_proj t)
    let u : (Ftilde.obj (TopVectBun.ofFinVect.obj R1)).total :=
      TopBunHom.toFun (Ftilde.map (TopVectBun.ofFinVect.map (topFiberIsoInv t.1))) u'
    have hu_incl : TopBunHom.toFun (Ftilde.map (topIncl t.1)) u = s t := by
      change TopBunHom.toFun
        (Ftilde.map (TopVectBun.ofFinVect.map (topFiberIsoInv t.1)) ≫ Ftilde.map (topIncl t.1)) u' =
        s t
      rw [← Ftilde.map_comp]
      have hmid : TopVectBun.ofFinVect.map (topFiberIsoInv t.1) ≫ topIncl t.1 =
          trivialTopLineBun.fiberIncl t.1 := by
        unfold topIncl
        rw [← Category.assoc, ← TopVectBun.ofFinVect.map_comp, topFiberIsoInv_comp_topFiberIso,
          TopVectBun.ofFinVect.map_id, Category.id_comp]
      rw [hmid]
      exact hu'
    have hu_eq : u = ptEquiv R1 (x t) := by
      have hpr : TopBunHom.toFun (Ftilde.map topPr2) (s t) = u := by
        rw [← hu_incl]
        change TopBunHom.toFun (Ftilde.map (topIncl t.1) ≫ Ftilde.map topPr2) u = u
        rw [← Ftilde.map_comp, topIncl_comp_topPr2, Ftilde.map_id]
        rfl
      change u = ptEquiv R1 ((ptEquiv R1).symm (TopBunHom.toFun (Ftilde.map topPr2) (s t)))
      rw [hpr, (ptEquiv R1).apply_symm_apply]
    have hstep : TopBunHom.toFun (Ftilde.map topPr2)
        (TopBunHom.toFun (Ftilde.map topExpAut) (s t)) =
        ptEquiv R1 ((discreteFunctor.map (scaleHom (Real.exp t.1))) (x t)) := by
      rw [← hu_incl, hu_eq]
      change TopBunHom.toFun
        (Ftilde.map (topIncl t.1) ≫ Ftilde.map topExpAut ≫ Ftilde.map topPr2) (ptEquiv R1 (x t)) = _
      rw [← Ftilde.map_comp, ← Ftilde.map_comp, topIncl_comp_topExpAut_comp_topPr2]
      exact hpt (scaleHom (Real.exp t.1)) (x t)
    change (ptEquiv R1).symm (TopBunHom.toFun (Ftilde.map topPr2)
      (TopBunHom.toFun (Ftilde.map topExpAut) (s t))) = Real.exp t.1
    rw [hstep, (ptEquiv R1).symm_apply_apply]
    have hxt : x t = x0 := hx_const t
    rw [hxt]
    change Real.exp t.1 * (1 : ℝ) = Real.exp t.1
    exact mul_one _
  have hhalf : ε / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hzc : (z ⟨ε / 2, hhalf⟩ : ℝ) = (z ⟨0, h0Ioo⟩ : ℝ) :=
    hconst_of_cont z hz_cont ⟨ε / 2, hhalf⟩
  rw [hz_eq ⟨ε / 2, hhalf⟩, hz_eq ⟨0, h0Ioo⟩] at hzc
  have hne : ε / 2 ≠ 0 := by linarith
  exact hne (Real.exp_injective hzc)

/-! ### Part 2: Smooth case -/

/-- A type copy of `ℂ` with no pre-existing `Algebra ℝ` instance, used to lift a twisted
embedding of a transcendence subalgebra via `IsAlgClosed.lift` without instance diamonds. -/
def CopyC : Type := ℂ

instance : Field CopyC := inferInstanceAs (Field ℂ)
instance : IsAlgClosed CopyC := inferInstanceAs (IsAlgClosed ℂ)

/-- Ring isomorphism between `CopyC` and `ℂ`. -/
def copyCEquiv : CopyC ≃+* ℂ := RingEquiv.refl ℂ

/-- Lift an injective ring homomorphism from an algebraic-base subalgebra `A ⊆ ℝ` into `CopyC`
to a ring homomorphism `ℝ →+* ℂ` agreeing with it on `A`. -/
def liftFromSubalgebra (A : Subalgebra ℚ ℝ) [Algebra.IsAlgebraic A ℝ]
    (ψ : A →+* CopyC) (hψ_inj : Function.Injective ψ) :
    {σ : ℝ →+* ℂ // ∀ x : A, σ x.1 = copyCEquiv (ψ x)} :=
  letI : Algebra A CopyC := ψ.toAlgebra
  haveI : Module.IsTorsionFree A CopyC :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun {r x} hrx => by
      change ψ r * x = 0 at hrx
      rcases mul_eq_zero.mp hrx with hr | hx
      · exact Or.inl (hψ_inj (hr.trans (map_zero ψ).symm))
      · exact Or.inr hx
  let σ_alg : ℝ →ₐ[A] CopyC := IsAlgClosed.lift
  ⟨copyCEquiv.toRingHom.comp σ_alg.toRingHom, fun x => by
    change copyCEquiv (σ_alg x.1) = copyCEquiv (ψ x)
    congr 1
    exact σ_alg.commutes x⟩

/-- Existence of a discontinuous ring homomorphism `ℝ →+* ℂ` (specifically one different from
`Complex.ofRealHom`). -/
theorem exists_discontinuous_ringHom_real_complex :
    ∃ σ : ℝ →+* ℂ, σ ≠ Complex.ofRealHom := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hs_nonempty : s.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have halg_adjoin : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ :=
      hs.isAlgebraic
    have hrange : Set.range ((↑) : s → ℝ) = ∅ := by
      ext r
      simp [hempty]
    have halg : Algebra.IsAlgebraic ℚ ℝ := by
      constructor
      intro r
      have hr := halg_adjoin.isAlgebraic r
      rw [hrange, Algebra.adjoin_empty] at hr
      obtain ⟨p, hp0, hpr⟩ := hr
      let eBot : (⊥ : Subalgebra ℚ ℝ) ≃ₐ[ℚ] ℚ := Algebra.botEquiv ℚ ℝ
      refine ⟨p.map eBot.toRingHom, ?_, ?_⟩
      · intro h0
        apply hp0
        exact Polynomial.map_injective eBot.toRingHom eBot.injective (by simpa using h0)
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℚ ℝ).comp eBot.toRingHom =
            algebraMap (⊥ : Subalgebra ℚ ℝ) ℝ := by
          apply RingHom.ext
          intro ⟨x, hx⟩
          obtain ⟨q, rfl⟩ := Algebra.mem_bot.mp hx
          change (algebraMap ℚ ℝ) (eBot (eBot.symm q)) = (algebraMap ℚ ℝ) q
          rw [eBot.apply_symm_apply]
        rw [hcomp]
        exact hpr
    have hcnt_poly : Countable (Polynomial ℚ) := by
      let f : Polynomial ℚ → (ℕ →₀ ℚ) := fun p =>
        Finsupp.onFinset p.support p.coeff (fun _ h => Polynomial.mem_support_iff.mpr h)
      have hf : Function.Injective f := by
        intro p q hpq
        refine Polynomial.ext fun n => ?_
        have h := congr_arg (fun g : ℕ →₀ ℚ => g n) hpq
        simpa [f] using h
      exact Function.Injective.countable hf
    have hcov : (Set.univ : Set ℝ) ⊆
        ⋃ p : Polynomial ℚ, ⋃ (_ : p ≠ 0), {r : ℝ | Polynomial.aeval r p = 0} := by
      intro r _
      obtain ⟨p, hp0, hpr⟩ := halg.isAlgebraic r
      exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp0, hpr⟩⟩
    have hcnt_univ : (Set.univ : Set ℝ).Countable := by
      refine Set.Countable.mono hcov (Set.countable_iUnion fun p => Set.countable_iUnion fun hp => ?_)
      have hfin : {r : ℝ | Polynomial.aeval r p = 0}.Finite := by
        have hsub : {r : ℝ | Polynomial.aeval r p = 0} ⊆
            ((p.map (algebraMap ℚ ℝ)).roots.toFinset : Set ℝ) := by
          intro r hr
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp), Polynomial.IsRoot.def,
            Polynomial.eval_map, ← Polynomial.aeval_def]
          exact hr
        exact Set.Finite.subset (Finset.finite_toSet _) hsub
      exact hfin.countable
    exact Cardinal.not_countable_real hcnt_univ
  obtain ⟨a, ha⟩ := hs_nonempty
  let e : MvPolynomial s ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ)) :=
    hs.1.aevalEquiv
  have ha_ne : a ≠ 0 := by
    intro h0
    have hX0 : (MvPolynomial.X ⟨a, ha⟩ : MvPolynomial s ℚ) = 0 := by
      apply e.injective
      apply Subtype.ext
      simpa [e, AlgebraicIndependent.aevalEquiv] using h0
    have h10 : (1 : ℚ) = 0 := by
      have hcoeff := congr_arg (MvPolynomial.coeff (Finsupp.single (⟨a, ha⟩ : s) 1)) hX0
      simp [MvPolynomial.coeff_X] at hcoeff
    exact one_ne_zero h10
  let negPoly : MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial s ℚ :=
    MvPolynomial.aeval (fun i : s => -(MvPolynomial.X i : MvPolynomial s ℚ))
  have hneg_inv : negPoly.comp negPoly = AlgHom.id ℚ (MvPolynomial s ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [negPoly]
  have hneg_inj : Function.Injective negPoly :=
    Function.LeftInverse.injective (g := negPoly) fun p => by
      simpa [AlgHom.comp_apply] using AlgHom.congr_fun hneg_inv p
  let A := Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))
  let ψ : A →+* CopyC :=
    copyCEquiv.symm.toRingHom.comp
      (Complex.ofRealHom.comp
        (A.val.toRingHom.comp (e.toRingHom.comp (negPoly.toRingHom.comp e.symm.toRingHom))))
  have hψ_inj : Function.Injective ψ :=
    copyCEquiv.symm.injective.comp
      (Complex.ofReal_injective.comp
        (Subtype.val_injective.comp (e.injective.comp (hneg_inj.comp e.symm.injective))))
  have halgA : Algebra.IsAlgebraic A ℝ := hs.isAlgebraic
  let lifted := @liftFromSubalgebra A halgA ψ hψ_inj
  refine ⟨lifted.1, ?_⟩
  intro heq
  have haA : a ∈ A := Algebra.subset_adjoin ⟨⟨a, ha⟩, rfl⟩
  have h1 : lifted.1 a = copyCEquiv (ψ ⟨a, haA⟩) := lifted.2 ⟨a, haA⟩
  have he_symm : e.symm ⟨a, haA⟩ = MvPolynomial.X ⟨a, ha⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    simp [e, AlgebraicIndependent.aevalEquiv]
  have h2 : copyCEquiv (ψ ⟨a, haA⟩) = -(a : ℂ) := by
    change Complex.ofRealHom (A.val (e (negPoly (e.symm ⟨a, haA⟩)))) = -(a : ℂ)
    rw [he_symm]
    simp only [negPoly, MvPolynomial.aeval_X, map_neg]
    have h3 : (A.val (e (MvPolynomial.X ⟨a, ha⟩)) : ℝ) = a := by
      simp [e, AlgebraicIndependent.aevalEquiv]
    rw [h3]
    simp
  have h3 : lifted.1 a = (a : ℂ) := RingHom.congr_fun heq a
  rw [h2] at h1
  have hneg_eq : (a : ℂ) = -(a : ℂ) := h3.symm.trans h1
  have ha0 : (a : ℂ) = 0 := by
    have h4 : (2 : ℂ) * (a : ℂ) = 0 := by
      calc (2 : ℂ) * (a : ℂ) = (a : ℂ) + (a : ℂ) := by ring
        _ = (a : ℂ) + -(a : ℂ) := by nth_rw 2 [hneg_eq]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
  exact ha_ne (Complex.ofReal_eq_zero.mp ha0)

/-- Any ring homomorphism `ℝ →+* ℂ` that is continuous at `1` equals `Complex.ofRealHom`. -/
lemma ringHom_eq_ofReal_of_continuousAt_one (σ : ℝ →+* ℂ) (hcont : ContinuousAt σ 1) :
    σ = Complex.ofRealHom := by
  have hcont_all : Continuous σ := by
    rw [continuous_iff_continuousAt]
    intro r0
    have hshift : ContinuousAt (fun r : ℝ => σ (r - r0 + 1) + σ (r0 - 1)) r0 := by
      have h1 : ContinuousAt (fun r : ℝ => r - r0 + 1) r0 :=
        (continuousAt_id.sub continuousAt_const).add continuousAt_const
      have hcont' : ContinuousAt σ (r0 - r0 + 1) := by
        simpa [sub_self] using hcont
      have h2 : ContinuousAt (fun r : ℝ => σ (r - r0 + 1)) r0 :=
        ContinuousAt.comp (g := σ) (f := fun r : ℝ => r - r0 + 1) hcont' h1
      exact h2.add continuousAt_const
    refine hshift.congr (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [← map_add]
    congr 1
    ring
  ext r
  have hdense : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  exact congr_fun (hdense.equalizer hcont_all Complex.continuous_ofReal (by
    funext q
    simp)) r

/-- Wrapper around `ℂ` whose `ℝ`-module structure is twisted by a ring homomorphism `σ : ℝ →+* ℂ`. -/
structure TwistedComplex (σ : ℝ →+* ℂ) where
  val : ℂ

namespace TwistedComplex

variable {σ : ℝ →+* ℂ}

/-- Underlying bijection `TwistedComplex σ ≃ ℂ`. -/
def equiv (σ : ℝ →+* ℂ) : TwistedComplex σ ≃ ℂ where
  toFun x := x.val
  invFun z := ⟨z⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : AddCommGroup (TwistedComplex σ) := (TwistedComplex.equiv σ).addCommGroup
instance : Module ℂ (TwistedComplex σ) := (TwistedComplex.equiv σ).module ℂ
instance : Module ℝ (TwistedComplex σ) := Module.compHom (TwistedComplex σ) σ

instance : SMulCommClass ℝ ℂ (TwistedComplex σ) where
  smul_comm r c x := by
    cases x
    change TwistedComplex.mk (σ r * (c * _)) = TwistedComplex.mk (c * (σ r * _))
    congr 1
    ring

instance : SMulCommClass ℂ ℝ (TwistedComplex σ) := SMulCommClass.symm ℝ ℂ (TwistedComplex σ)

/-- The `ℂ`-linear equivalence between `TwistedComplex σ` and `ℂ`. -/
def toComplex : TwistedComplex σ ≃ₗ[ℂ] ℂ where
  toEquiv := TwistedComplex.equiv σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end TwistedComplex

/-- The twisted complexification of a finite-dimensional real vector space `V`, constructed
covariantly as the `ℂ`-dual of `V →ₗ[ℝ] TwistedComplex σ` with its standard `ℝ ⊆ ℂ` vector space
structure. -/
abbrev TwistedSpace (σ : ℝ →+* ℂ) (V : FinVect) : Type :=
  (V →ₗ[ℝ] TwistedComplex σ) →ₗ[ℂ] ℂ

/-- `V →ₗ[ℝ] TwistedComplex σ` is finite-dimensional over `ℂ`. -/
instance twistedHom_finite (σ : ℝ →+* ℂ) (V : FinVect) :
    Module.Finite ℂ (V →ₗ[ℝ] TwistedComplex σ) := by
  let b := Module.finBasis ℝ V
  let e : (V →ₗ[ℝ] TwistedComplex σ) ≃ₗ[ℂ] (Fin (Module.finrank ℝ V) → ℂ) :=
    { toFun := fun f i => (f (b i)).val
      invFun := fun g =>
        b.constr ℝ (fun i => TwistedComplex.mk (g i))
      left_inv := fun f => by
        apply b.ext
        intro i
        simp
      right_inv := fun g => by
        funext i
        simp
      map_add' := fun _ _ => by
        funext i
        rfl
      map_smul' := fun _ _ => by
        funext i
        rfl }
  exact Module.Finite.equiv e.symm

/-- `TwistedSpace σ V` is finite-dimensional over `ℝ`. -/
instance twistedSpace_finite (σ : ℝ →+* ℂ) (V : FinVect) :
    Module.Finite ℝ (TwistedSpace σ V) :=
  Module.Finite.trans ℂ (TwistedSpace σ V)

/-- `TwistedSpace σ V` as an object of `FinVect`. -/
abbrev twistedFinVectObj (σ : ℝ →+* ℂ) (V : FinVect) : FinVect :=
  FGModuleCat.of ℝ (TwistedSpace σ V)

/-- Action of a linear map `T : V ⟶ W` on `TwistedSpace σ`. -/
def twistedFinVectMap (σ : ℝ →+* ℂ) {V W : FinVect} (T : V ⟶ W) :
    twistedFinVectObj σ V ⟶ twistedFinVectObj σ W :=
  FGModuleCat.ofHom
    { toFun := fun Φ =>
        { toFun := fun g => Φ (g.comp T.hom.hom)
          map_add' := fun g₁ g₂ => by
            have h : (g₁ + g₂).comp T.hom.hom = g₁.comp T.hom.hom + g₂.comp T.hom.hom := by
              ext v
              rfl
            rw [h, map_add]
          map_smul' := fun c g => by
            have h : (c • g).comp T.hom.hom = c • (g.comp T.hom.hom) := by
              ext v
              rfl
            rw [h, map_smul]
            rfl }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The twisted complexification functor `FinVect ⥤ SmoothMan` induced by `σ : ℝ →+* ℂ`. -/
def twistedFunctor (σ : ℝ →+* ℂ) : FinVect ⥤ SmoothMan where
  obj V := SmoothMan.ofFinVect (twistedFinVectObj σ V)
  map T := SmoothMan.mapFinVect (twistedFinVectMap σ T)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical `ℝ`-linear map `r ↦ ⟨σ r⟩` from `ℝ` to `TwistedComplex σ`. -/
def twistedUnitMap (σ : ℝ →+* ℂ) : R1 →ₗ[ℝ] TwistedComplex σ where
  toFun r := ⟨σ r⟩
  map_add' r s := by
    change TwistedComplex.mk (σ (r + s)) = TwistedComplex.mk (σ r + σ s)
    rw [map_add]
  map_smul' r s := by
    change TwistedComplex.mk (σ (r * s)) = TwistedComplex.mk (σ r * σ s)
    rw [map_mul]

/-- The canonical `ℝ`-linear equivalence `TwistedSpace σ R1 ≃ₗ[ℝ] ℂ`. -/
def twistedR1Equiv (σ : ℝ →+* ℂ) :
    TwistedSpace σ R1 ≃ₗ[ℝ] ℂ where
  toFun Φ := Φ (twistedUnitMap σ)
  invFun z :=
    { toFun := fun g => z * (g 1).val
      map_add' := fun g₁ g₂ => by
        change z * ((g₁ 1).val + (g₂ 1).val) = z * (g₁ 1).val + z * (g₂ 1).val
        ring
      map_smul' := fun c g => by
        change z * (c * (g 1).val) = c * (z * (g 1).val)
        ring }
  left_inv Φ := by
    apply LinearMap.ext
    intro g
    have hg : g = (g 1).val • twistedUnitMap σ := by
      apply LinearMap.ext
      intro r
      have h1 : g r = r • g 1 := by
        simpa using map_smul g r (1 : ℝ)
      rw [h1]
      change TwistedComplex.mk (σ r * (g 1).val) = TwistedComplex.mk ((g 1).val * σ r)
      congr 1
      ring
    conv_rhs => rw [hg]
    rw [map_smul]
    change Φ (twistedUnitMap σ) * (g 1).val = (g 1).val * Φ (twistedUnitMap σ)
    ring
  right_inv z := by
    change z * σ 1 = z
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical homeomorphism `(twistedFunctor σ).obj R1 ≃ₜ ℂ`. -/
def twistedR1Homeo (σ : ℝ →+* ℂ) :
    ((twistedFunctor σ).obj R1).carrier ≃ₜ ℂ :=
  haveI : Module.Finite ℝ (TwistedSpace σ R1) := twistedSpace_finite σ R1
  letI : TopologicalSpace (TwistedSpace σ R1) := finVectTop (twistedFinVectObj σ R1)
  let hV := finVectHomeo (twistedFinVectObj σ R1)
  let e : TwistedSpace σ R1 ≃ₗ[ℝ] ℂ := twistedR1Equiv σ
  let L : (Fin (Module.finrank ℝ (TwistedSpace σ R1)) → ℝ) →ₗ[ℝ] ℂ :=
    e.toLinearMap.comp (Module.finBasis ℝ (TwistedSpace σ R1)).equivFun.symm.toLinearMap
  let Linv : ℂ →ₗ[ℝ] (Fin (Module.finrank ℝ (TwistedSpace σ R1)) → ℝ) :=
    (Module.finBasis ℝ (TwistedSpace σ R1)).equivFun.toLinearMap.comp e.symm.toLinearMap
  { toEquiv := e.toEquiv
    continuous_toFun := by
      have hc : Continuous (fun v : TwistedSpace σ R1 => L (hV v)) :=
        L.continuous_of_finiteDimensional.comp hV.continuous
      refine hc.congr fun v => ?_
      change e ((Module.finBasis ℝ (TwistedSpace σ R1)).equivFun.symm
        ((Module.finBasis ℝ (TwistedSpace σ R1)).equivFun v)) = e v
      simp
    continuous_invFun := by
      have hc : Continuous (fun z : ℂ => hV.symm (Linv z)) :=
        hV.symm.continuous.comp Linv.continuous_of_finiteDimensional
      refine hc.congr fun z => ?_
      change (Module.finBasis ℝ (TwistedSpace σ R1)).equivFun.symm
        ((Module.finBasis ℝ (TwistedSpace σ R1)).equivFun (e.symm z)) = e.symm z
      simp }

lemma twistedR1Homeo_map_scale (σ : ℝ →+* ℂ) (c : ℝ)
    (Φ : ((twistedFunctor σ).obj R1).carrier) :
    twistedR1Homeo σ (((twistedFunctor σ).map (scaleHom c)).toFun Φ) =
      σ c * twistedR1Homeo σ Φ := by
  let Φ' : TwistedSpace σ R1 := Φ
  have hcomp : (twistedUnitMap σ).comp (c • LinearMap.id) = σ c • twistedUnitMap σ := by
    apply LinearMap.ext
    intro r
    change TwistedComplex.mk (σ (c * r)) = TwistedComplex.mk (σ c * σ r)
    rw [map_mul]
  calc twistedR1Homeo σ (((twistedFunctor σ).map (scaleHom c)).toFun Φ)
      = Φ' ((twistedUnitMap σ).comp (c • LinearMap.id)) := rfl
    _ = Φ' (σ c • twistedUnitMap σ) := by rw [hcomp]
    _ = σ c * Φ' (twistedUnitMap σ) := by rw [map_smul]; rfl
    _ = σ c * twistedR1Homeo σ Φ := rfl

/-- The real line `ℝ` as a `SmoothMan`. -/
abbrev realMan : SmoothMan where
  carrier := ℝ
  model := ℝ
  modelNorm := inferInstance
  modelSpace := inferInstance
  modelFin := inferInstance
  top := inferInstance
  t2 := inferInstance
  secondCountable := inferInstance
  charted := inferInstance
  smooth := inferInstance

/-- The plane `ℝ × ℝ` as a `SmoothMan`. -/
abbrev realProdMan : SmoothMan where
  carrier := ℝ × ℝ
  model := ℝ × ℝ
  modelNorm := inferInstance
  modelSpace := inferInstance
  modelFin := inferInstance
  top := inferInstance
  t2 := inferInstance
  secondCountable := inferInstance
  charted := inferInstance
  smooth := inferInstance

/-- The trivial smooth real line bundle `ℝ × ℝ → ℝ` as an object of `SmoothVectBun`. -/
abbrev trivialSmoothLineBun : SmoothVectBun where
  base := realMan
  total := realProdMan
  proj := ⟨Prod.fst, (contDiff_fst (E := ℝ) (F := ℝ)).contMDiff⟩
  fiberAdd := fun _ => inferInstance
  fiberMod := fun _ => inferInstance
  fiberFin := fun _ => inferInstance
  locallyTrivial := fun _ =>
    ⟨⊤, 1, trivial,
      { toFun := fun p => (⟨p.1.1, trivial⟩, fun _ => p.1.2)
        invFun := fun q => ⟨(q.1.1, q.2 0), trivial⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, v⟩ => by
          refine Prod.ext rfl (funext fun i => ?_)
          fin_cases i
          rfl
        contMDiff_toFun := by
          refine ContMDiff.prodMk ?_ ?_
          · rw [← ContMDiff.subtypeVal_comp_iff]
            exact ((contDiff_fst (E := ℝ) (F := ℝ)).contMDiff).comp contMDiff_subtype_val
          · refine contMDiff_pi_space.mpr fun _ => ?_
            exact ((contDiff_snd (E := ℝ) (F := ℝ)).contMDiff).comp contMDiff_subtype_val
        contMDiff_invFun := by
          rw [← ContMDiff.subtypeVal_comp_iff]
          let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)
          exact (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
            (p0.contDiff.contMDiff.comp contMDiff_snd) },
      fun _ => rfl,
      fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩

/-- Identification of `R1` with the fiber of `trivialSmoothLineBun` over `t`. -/
def smoothFiberIso (t : ℝ) : R1 ⟶ trivialSmoothLineBun.fiberObj t :=
  FGModuleCat.ofHom
    { toFun := fun v => ⟨(t, v), rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Inverse identification of the fiber of `trivialSmoothLineBun` over `t` with `R1`. -/
def smoothFiberIsoInv (t : ℝ) : trivialSmoothLineBun.fiberObj t ⟶ R1 :=
  FGModuleCat.ofHom
    { toFun := fun p => p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma smoothFiberIsoInv_comp_smoothFiberIso (t : ℝ) :
    smoothFiberIsoInv t ≫ smoothFiberIso t = 𝟙 (trivialSmoothLineBun.fiberObj t) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  rcases p with ⟨⟨t', v⟩, ht⟩
  cases ht
  rfl

/-- Fiber inclusion `SmoothVectBun.ofFinVect R1 ⟶ trivialSmoothLineBun` over `t : ℝ`. -/
def smoothIncl (t : ℝ) :
    SmoothVectBun.ofFinVect.obj R1 ⟶ trivialSmoothLineBun :=
  SmoothVectBun.ofFinVect.map (smoothFiberIso t) ≫ trivialSmoothLineBun.fiberIncl t

/-- Any linear map from `ℝ × ℝ` to a finite-dimensional real vector space `V` is smooth into
`SmoothMan.ofFinVect V`. -/
def smoothOfLinear (V : FinVect) (f : ℝ × ℝ →ₗ[ℝ] V) :
    SmoothManHom realProdMan (SmoothMan.ofFinVect V) where
  toFun := f
  contMDiff := by
    let MV := SmoothMan.ofFinVect V
    let _ : TopologicalSpace V := MV.top
    let _ : ChartedSpace (Fin (Module.finrank ℝ V) → ℝ) V := MV.charted
    let L : ℝ × ℝ →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      (Module.finBasis ℝ V).equivFun.toLinearMap.comp f
    intro x
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun p : ℝ × ℝ => f p) :=
        continuous_induced_rng.mpr L.continuous_of_finiteDimensional
      exact hcont.continuousAt
    · exact (L.toContinuousLinearMap.contDiff (n := (∞ : WithTop ℕ∞))).contDiffAt.contDiffWithinAt.congr
        (fun _ _ => by simp [extChartAt, chartAt_self_eq, SmoothMan.ofFinVect, finVectHomeo, L])
        (by simp [extChartAt, chartAt_self_eq, SmoothMan.ofFinVect, finVectHomeo, L])

/-- Smooth second projection `realProdMan ⟶ SmoothMan.ofFinVect R1`. -/
def smoothSndR1 : SmoothManHom realProdMan (SmoothMan.ofFinVect R1) :=
  smoothOfLinear R1 (LinearMap.snd ℝ ℝ ℝ)

/-- Smooth projection `trivialSmoothLineBun ⟶ SmoothVectBun.ofFinVect R1` sending `(t, v) ↦ v`. -/
def smoothPr2 : trivialSmoothLineBun ⟶ SmoothVectBun.ofFinVect.obj R1 :=
  let b0 : (SmoothVectBun.ofFinVectObj R1).base.carrier := (0 : Fin 0 → ℝ)
  SmoothVectBunHom.mk
    (E₁ := trivialSmoothLineBun)
    (E₂ := SmoothVectBun.ofFinVectObj R1)
    smoothSndR1
    ⟨fun _ => b0, contMDiff_const⟩
    (fun _ => rfl)
    (fun _ =>
      ⟨{ toFun := fun p => ⟨p.1.2, rfl⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl },
       fun _ => rfl⟩)

/-- The smooth vector bundle automorphism `(t, v) ↦ (t, exp t * v)` of `trivialSmoothLineBun`. -/
def smoothExpAut : trivialSmoothLineBun ⟶ trivialSmoothLineBun :=
  SmoothVectBunHom.mk
    (E₁ := trivialSmoothLineBun)
    (E₂ := trivialSmoothLineBun)
    { toFun := fun p => (p.1, Real.exp p.1 * p.2)
      contMDiff := by
        have hexp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => (p.1, Real.exp p.1 * p.2)) :=
          contDiff_fst.prodMk ((Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd)
        exact hexp.contMDiff }
    ⟨id, contMDiff_id⟩
    (fun _ => rfl)
    (fun b =>
      ⟨{ toFun := fun p => ⟨(p.1.1, Real.exp p.1.1 * p.1.2), p.2⟩
         map_add' := fun x y => by
           apply Subtype.ext
           have hx : x.1.1 = b := x.2
           have hy : y.1.1 = b := y.2
           change (b, Real.exp b * (x.1.2 + y.1.2)) =
             (b, Real.exp x.1.1 * x.1.2 + Real.exp y.1.1 * y.1.2)
           rw [hx, hy, mul_add]
         map_smul' := fun c x => by
           apply Subtype.ext
           have hx : x.1.1 = b := x.2
           change (b, Real.exp b * (c * x.1.2)) = (b, c * (Real.exp x.1.1 * x.1.2))
           rw [hx]
           congr 1
           ring },
       fun _ => rfl⟩)

lemma smoothIncl_comp_smoothPr2 (t : ℝ) :
    smoothIncl t ≫ smoothPr2 = 𝟙 (SmoothVectBun.ofFinVect.obj R1) := by
  change SmoothVectBunHom.mk _ _ _ _ = SmoothVectBunHom.mk _ _ _ _
  congr 1
  congr 1
  funext b i
  exact Fin.elim0 i

lemma smoothIncl_comp_smoothExpAut_comp_smoothPr2 (t : ℝ) :
    smoothIncl t ≫ smoothExpAut ≫ smoothPr2 =
      SmoothVectBun.ofFinVect.map (scaleHom (Real.exp t)) := by
  change SmoothVectBunHom.mk _ _ _ _ = SmoothVectBunHom.mk _ _ _ _
  congr 1

theorem no_smooth_lift :
    ¬ ∀ F : FinVect ⥤ SmoothMan, ∃ Ftilde : SmoothVectBun ⥤ SmoothBun, IsSmoothLift F Ftilde := by
  intro hall
  obtain ⟨σ, hσ_ne⟩ := exists_discontinuous_ringHom_real_complex
  obtain ⟨Ftilde, baseEquiv, ptEquiv, hbase, hpt, hsurj⟩ := hall (twistedFunctor σ)
  let baseE := (baseEquiv trivialSmoothLineBun).toHomeomorph
  let ptR1 := (ptEquiv R1).toHomeomorph
  let b0 : (Ftilde.obj trivialSmoothLineBun).base.carrier := baseE.symm 0
  obtain ⟨U, F', hb0U, e, he_proj⟩ := (Ftilde.obj trivialSmoothLineBun).locallyTrivial b0
  let eH := e.toHomeomorph
  let V : Set ℝ := baseE.symm ⁻¹' (U : Set (Ftilde.obj trivialSmoothLineBun).base.carrier)
  have hVopen : IsOpen V := U.isOpen.preimage baseE.symm.continuous
  have h0V : (0 : ℝ) ∈ V := hb0U
  let x0 : ((twistedFunctor σ).obj R1).carrier := (twistedR1Homeo σ).symm 1
  let w0 : (Ftilde.obj trivialSmoothLineBun).total.carrier :=
    (SmoothBunHom.toFun (Ftilde.map (smoothIncl 0))).toFun (ptEquiv R1 x0)
  have hw0_proj : (Ftilde.obj trivialSmoothLineBun).proj.toFun w0 = b0 := by
    apply (baseEquiv trivialSmoothLineBun).injective
    have h1 := (Ftilde.map (smoothIncl 0)).comm (ptEquiv R1 x0)
    have h2 := hbase (smoothIncl 0)
      ((Ftilde.obj (SmoothVectBun.ofFinVect.obj R1)).proj.toFun (ptEquiv R1 x0))
    calc baseEquiv trivialSmoothLineBun ((Ftilde.obj trivialSmoothLineBun).proj.toFun w0)
        = baseEquiv trivialSmoothLineBun
            ((SmoothBunHom.baseFun (Ftilde.map (smoothIncl 0))).toFun
              ((Ftilde.obj (SmoothVectBun.ofFinVect.obj R1)).proj.toFun (ptEquiv R1 x0))) := by
          rw [h1]
      _ = (SmoothVectBunHom.baseFun (smoothIncl 0)).toFun
            (baseEquiv (SmoothVectBun.ofFinVect.obj R1)
              ((Ftilde.obj (SmoothVectBun.ofFinVect.obj R1)).proj.toFun (ptEquiv R1 x0))) := h2
      _ = 0 := rfl
      _ = baseEquiv trivialSmoothLineBun b0 :=
          ((baseEquiv trivialSmoothLineBun).apply_symm_apply 0).symm
  have hw0U : w0 ∈ smoothPreimage (Ftilde.obj trivialSmoothLineBun).proj U := by
    change (Ftilde.obj trivialSmoothLineBun).proj.toFun w0 ∈ U
    rw [hw0_proj]
    exact hb0U
  let y0 : F'.carrier := (e ⟨w0, hw0U⟩).2
  let s : V → (Ftilde.obj trivialSmoothLineBun).total.carrier := fun t =>
    (eH.symm (⟨baseE.symm t.1, t.2⟩, y0)).1
  have hs_cont : Continuous s :=
    continuous_subtype_val.comp
      (eH.symm.continuous.comp
        ((baseE.symm.continuous.comp continuous_subtype_val).subtype_mk _ |>.prodMk
          continuous_const))
  have hs_proj : ∀ t : V,
      baseEquiv trivialSmoothLineBun ((Ftilde.obj trivialSmoothLineBun).proj.toFun (s t)) = t.1 := by
    intro t
    have h1 := he_proj (e.symm (⟨baseE.symm t.1, t.2⟩, y0))
    rw [e.apply_symm_apply] at h1
    change baseEquiv trivialSmoothLineBun
      ((Ftilde.obj trivialSmoothLineBun).proj.toFun (e.symm (⟨baseE.symm t.1, t.2⟩, y0)).1) = t.1
    rw [← h1]
    exact (baseEquiv trivialSmoothLineBun).apply_symm_apply t.1
  have hs_zero : s ⟨0, h0V⟩ = w0 := by
    change (e.symm (⟨b0, hb0U⟩, y0)).1 = w0
    have hpair : (⟨b0, hb0U⟩, y0) = e ⟨w0, hw0U⟩ := by
      refine Prod.ext (Subtype.ext ?_) rfl
      exact ((he_proj ⟨w0, hw0U⟩).trans hw0_proj).symm
    rw [hpair, e.symm_apply_apply]
  let x : V → ((twistedFunctor σ).obj R1).carrier := fun t =>
    ptR1.symm ((SmoothBunHom.toFun (Ftilde.map smoothPr2)).toFun (s t))
  let z : V → ((twistedFunctor σ).obj R1).carrier := fun t =>
    ptR1.symm ((SmoothBunHom.toFun (Ftilde.map smoothPr2)).toFun
      ((SmoothBunHom.toFun (Ftilde.map smoothExpAut)).toFun (s t)))
  have hx_cont : Continuous x :=
    ptR1.symm.continuous.comp ((Ftilde.map smoothPr2).toFun.contMDiff.continuous.comp hs_cont)
  have hz_cont : Continuous z :=
    ptR1.symm.continuous.comp
      ((Ftilde.map smoothPr2).toFun.contMDiff.continuous.comp
        ((Ftilde.map smoothExpAut).toFun.contMDiff.continuous.comp hs_cont))
  let xc : V → ℂ := fun t => twistedR1Homeo σ (x t)
  let zc : V → ℂ := fun t => twistedR1Homeo σ (z t)
  have hxc_cont : Continuous xc := (twistedR1Homeo σ).continuous.comp hx_cont
  have hzc_cont : Continuous zc := (twistedR1Homeo σ).continuous.comp hz_cont
  have hxc_zero : xc ⟨0, h0V⟩ = 1 := by
    change twistedR1Homeo σ
      (ptR1.symm ((SmoothBunHom.toFun (Ftilde.map smoothPr2)).toFun (s ⟨0, h0V⟩))) = 1
    rw [hs_zero]
    have hcomp : (SmoothBunHom.toFun (Ftilde.map smoothPr2)).toFun
        ((SmoothBunHom.toFun (Ftilde.map (smoothIncl 0))).toFun (ptEquiv R1 x0)) = ptEquiv R1 x0 := by
      change (SmoothBunHom.toFun (Ftilde.map (smoothIncl 0) ≫ Ftilde.map smoothPr2)).toFun
        (ptEquiv R1 x0) = _
      rw [← Ftilde.map_comp, smoothIncl_comp_smoothPr2, Ftilde.map_id]
      rfl
    rw [hcomp]
    change twistedR1Homeo σ ((ptEquiv R1).symm (ptEquiv R1 x0)) = 1
    rw [(ptEquiv R1).symm_apply_apply]
    exact (twistedR1Homeo σ).apply_symm_apply 1
  have hzc_eq : ∀ t : V, zc t = σ (Real.exp t.1) * xc t := by
    intro t
    obtain ⟨u', hu'⟩ := hsurj trivialSmoothLineBun t.1 (s t) (hs_proj t)
    let u : (Ftilde.obj (SmoothVectBun.ofFinVect.obj R1)).total.carrier :=
      (SmoothBunHom.toFun (Ftilde.map (SmoothVectBun.ofFinVect.map (smoothFiberIsoInv t.1)))).toFun u'
    have hu_incl : (SmoothBunHom.toFun (Ftilde.map (smoothIncl t.1))).toFun u = s t := by
      change (SmoothBunHom.toFun
        (Ftilde.map (SmoothVectBun.ofFinVect.map (smoothFiberIsoInv t.1)) ≫
          Ftilde.map (smoothIncl t.1))).toFun u' = s t
      rw [← Ftilde.map_comp]
      have hmid : SmoothVectBun.ofFinVect.map (smoothFiberIsoInv t.1) ≫ smoothIncl t.1 =
          trivialSmoothLineBun.fiberIncl t.1 := by
        unfold smoothIncl
        rw [← Category.assoc, ← SmoothVectBun.ofFinVect.map_comp,
          smoothFiberIsoInv_comp_smoothFiberIso, SmoothVectBun.ofFinVect.map_id, Category.id_comp]
      rw [hmid]
      exact hu'
    have hu_eq : u = ptEquiv R1 (x t) := by
      have hpr : (SmoothBunHom.toFun (Ftilde.map smoothPr2)).toFun (s t) = u := by
        rw [← hu_incl]
        change (SmoothBunHom.toFun (Ftilde.map (smoothIncl t.1) ≫ Ftilde.map smoothPr2)).toFun u = u
        rw [← Ftilde.map_comp, smoothIncl_comp_smoothPr2, Ftilde.map_id]
        rfl
      change u = ptEquiv R1 ((ptEquiv R1).symm ((SmoothBunHom.toFun (Ftilde.map smoothPr2)).toFun (s t)))
      rw [hpr, (ptEquiv R1).apply_symm_apply]
    have hstep : (SmoothBunHom.toFun (Ftilde.map smoothPr2)).toFun
        ((SmoothBunHom.toFun (Ftilde.map smoothExpAut)).toFun (s t)) =
        ptEquiv R1 (((twistedFunctor σ).map (scaleHom (Real.exp t.1))).toFun (x t)) := by
      rw [← hu_incl, hu_eq]
      change (SmoothBunHom.toFun
        (Ftilde.map (smoothIncl t.1) ≫ Ftilde.map smoothExpAut ≫ Ftilde.map smoothPr2)).toFun
        (ptEquiv R1 (x t)) = _
      rw [← Ftilde.map_comp, ← Ftilde.map_comp, smoothIncl_comp_smoothExpAut_comp_smoothPr2]
      exact hpt (scaleHom (Real.exp t.1)) (x t)
    change twistedR1Homeo σ (ptR1.symm ((SmoothBunHom.toFun (Ftilde.map smoothPr2)).toFun
      ((SmoothBunHom.toFun (Ftilde.map smoothExpAut)).toFun (s t)))) = σ (Real.exp t.1) * xc t
    rw [hstep]
    change twistedR1Homeo σ ((ptEquiv R1).symm
      (ptEquiv R1 (((twistedFunctor σ).map (scaleHom (Real.exp t.1))).toFun (x t)))) = _
    rw [(ptEquiv R1).symm_apply_apply]
    exact twistedR1Homeo_map_scale σ (Real.exp t.1) (x t)
  have hWopen_sub : IsOpen {t : V | xc t ≠ 0} :=
    isOpen_ne_fun hxc_cont continuous_const
  have hσ_exp_contAt : ContinuousAt (fun t : ℝ => σ (Real.exp t)) 0 := by
    have hquot : ContinuousAt (fun t : V => zc t / xc t) ⟨0, h0V⟩ :=
      hzc_cont.continuousAt.div hxc_cont.continuousAt (by simp [hxc_zero])
    have hcomp_val : ContinuousAt (fun t : V => σ (Real.exp t.1)) ⟨0, h0V⟩ := by
      refine hquot.congr ?_
      have hne_nhds : {t : V | xc t ≠ 0} ∈ nhds (⟨0, h0V⟩ : V) :=
        hWopen_sub.mem_nhds (by simp [hxc_zero])
      filter_upwards [hne_nhds] with t ht
      rw [hzc_eq t, mul_div_cancel_right₀ _ ht]
    have hmap : ContinuousWithinAt (fun t : ℝ => σ (Real.exp t)) V 0 := by
      rwa [continuousWithinAt_iff_continuousAt_domRestrict _ h0V]
    exact hmap.continuousAt (hVopen.mem_nhds h0V)
  have hσ_contAt_one : ContinuousAt σ 1 := by
    have hlog : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hσ_exp' : ContinuousAt (fun t : ℝ => σ (Real.exp t)) (Real.log 1) := by
      simpa [Real.log_one] using hσ_exp_contAt
    have hcomp : ContinuousAt (fun u : ℝ => σ (Real.exp (Real.log u))) 1 :=
      ContinuousAt.comp (g := fun t : ℝ => σ (Real.exp t)) (f := Real.log) hσ_exp' hlog
    refine hcomp.congr ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with u hu
    rw [Real.exp_log hu]
  exact hσ_ne (ringHom_eq_ofReal_of_continuousAt_one σ hσ_contAt_one)

end

end OMA.P_mo_347542

theorem OMA.solution : type_of% @OMA.S_mo_347542.main :=
  ⟨OMA.P_mo_347542.no_top_lift, OMA.P_mo_347542.no_smooth_lift⟩
