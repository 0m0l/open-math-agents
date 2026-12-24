import OMAStatements.S_mo_509046

open OMA.S_mo_509046
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology Topology.Homotopy Set
open scoped unitInterval

namespace OMA.P_mo_509046

universe u v

abbrev G := ULift.{u} (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
abbrev E := ULift.{u} ℝ
abbrev B := ULift.{u} (AddCircle (1 : ℝ))
abbrev Q := OrbitSpace G.{u} G.{u}
def p : C(E.{u}, B.{u}) :=
  ⟨fun x => ⟨↑x.down⟩, continuous_uliftUp.comp ((AddCircle.continuous_mk' 1).comp continuous_uliftDown)⟩
def val (g : G) : ℝ := g.down.toAdd.val
lemma vsmul (g : G.{u}) (x : E.{u}) : (g • x).down = val g + x.down := rfl
lemma vc (g : G) : (val g : AddCircle (1 : ℝ)) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr g.down.toAdd.property
lemma pinv (g : G.{u}) (x : E.{u}) : p (g • x) = p x := by
  apply ULift.ext
  change (↑(val g + x.down) : AddCircle (1 : ℝ)) = ↑x.down
  rw [AddCircle.coe_add, vc, zero_add]
lemma val_inj : Function.Injective val.{u} := fun _ _ h => ULift.ext _ _ (Subtype.ext h)
instance : ContinuousSMul G.{u} E.{u} where
  continuous_smul := continuous_uliftUp.comp
    (((continuous_of_discreteTopology (f := val)).comp continuous_fst).add
      (continuous_uliftDown.comp continuous_snd))
lemma val_mul (a b : G.{u}) : val (a * b) = val a + val b := rfl
lemma val_inv (a : G.{u}) : val a⁻¹ = -val a := rfl
lemma val_one : val (1 : G.{u}) = 0 := rfl
instance : DiscreteTopology G.{u} := Homeomorph.ulift.discreteTopology_iff.mpr inferInstance
lemma discrete_components (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    Function.Bijective (ZerothHomotopy.mk (X := X)) :=
  ⟨fun _ _ h => by
    obtain ⟨path⟩ := Quotient.exact h
    exact path.source.symm.trans ((inferInstance : PreconnectedSpace I).constant
      path.continuous |>.trans path.target), ZerothHomotopy.mk_surjective⟩

instance : Subsingleton Q := ⟨by
  rintro ⟨x⟩ ⟨y⟩
  exact Quotient.sound ⟨x * y⁻¹, by simp [smul_eq_mul]⟩⟩

def tx : Bundle.Trivialization G (orbitProjection G G) where
  toPartialEquiv :=
    { toFun := fun x => (orbitProjection G G x, x)
      invFun := Prod.snd
      source := univ
      target := univ
      map_source' := by simp
      map_target' := by simp
      left_inv' := by simp
      right_inv' := fun _ _ => Prod.ext (Subsingleton.elim _ _) rfl }
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := ((orbitProjection G G).continuous.prodMk continuous_id).continuousOn
  continuousOn_invFun := continuous_snd.continuousOn
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun _ _ := rfl

noncomputable def sectionAt (a : ℝ) := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
lemma sec_eq (a : ℝ) (b : B.{u}) : p (ULift.up ((sectionAt a).symm b.down)) = b :=
  ULift.ext _ _ ((AddCircle.equivIco 1 a).symm_apply_apply b.down)

noncomputable def coordAt (a : ℝ) (x : E.{u}) : G.{u} :=
  ⟨Multiplicative.ofAdd ⟨x.down - (sectionAt a).symm (p x).down, by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrArg ULift.down (sec_eq a (p x))).symm⟩⟩

noncomputable def chart (a : ℝ) : Bundle.Trivialization G.{u} (p : E.{u} → B.{u}) where
  toPartialEquiv :=
    { toFun := fun x => (p x, coordAt a x)
      invFun := fun z => ⟨val z.2 + (sectionAt a).symm z.1.down⟩
      source := p ⁻¹' (ULift.down ⁻¹' (sectionAt a).target)
      target := (ULift.down ⁻¹' (sectionAt a).target) ×ˢ univ
      map_source' := fun _ hx => ⟨hx, trivial⟩
      map_target' := by
        intro z hz
        change (p (z.2 • ULift.up ((sectionAt a).symm z.1.down))).down ∈ (sectionAt a).target
        rw [pinv, sec_eq]
        exact hz.1
      left_inv' := fun x _ => ULift.ext _ _ (sub_add_cancel x.down _)
      right_inv' := by
        intro z _
        have h : p (z.2 • ULift.up ((sectionAt a).symm z.1.down)) = z.1 := by rw [pinv, sec_eq]
        refine Prod.ext h (val_inj ?_)
        change val z.2 + (sectionAt a).symm z.1.down - (sectionAt a).symm
          (p (z.2 • ULift.up ((sectionAt a).symm z.1.down))).down = val z.2
        rw [h, add_sub_cancel_right] }
  open_source := ((sectionAt a).open_target.preimage continuous_uliftDown).preimage p.continuous
  open_target := ((sectionAt a).open_target.preimage continuous_uliftDown).prod isOpen_univ
  continuousOn_toFun := by
    refine p.continuous.continuousOn.prodMk (continuous_uliftUp.continuousOn.comp ?_ (mapsTo_univ _ _))
    have h : ContinuousOn (fun x : E.{u} => x.down - (sectionAt a).symm (p x).down)
        (p ⁻¹' ULift.down ⁻¹' (sectionAt a).target) :=
      continuous_uliftDown.continuousOn.sub ((sectionAt a).continuousOn_invFun.comp
        (continuous_uliftDown.comp p.continuous).continuousOn (fun _ h => h))
    apply continuousOn_iff_continuous_restrict.mpr
    exact (continuousOn_iff_continuous_restrict.mp h).subtype_mk _
  continuousOn_invFun := continuous_uliftUp.continuousOn.comp
    (((continuous_of_discreteTopology (f := val)).comp continuous_snd).continuousOn.add
      ((sectionAt a).continuousOn_invFun.comp
        (continuous_uliftDown.comp continuous_fst).continuousOn (fun _ h => h.1))) (mapsTo_univ _ _)
  baseSet := ULift.down ⁻¹' (sectionAt a).target
  open_baseSet := (sectionAt a).open_target.preimage continuous_uliftDown
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

lemma chart_equiv (a : ℝ) : IsEquivariantTrivialization (chart.{u} a) := by
  intro g x _
  apply val_inj
  change (g • x).down - (sectionAt a).symm (p (g • x)).down =
    val g + (x.down - (sectionAt a).symm (p x).down)
  rw [pinv, vsmul]
  abel

lemma cover (b : B.{u}) : ∃ a : ℝ, b ∈ (chart a).baseSet := by
  obtain ⟨x, hx⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective b.down
  refine ⟨x - 1/2, ?_⟩
  change b.down ∈ (sectionAt (x - 1/2)).target
  rw [← hx]
  apply (sectionAt (x - 1/2)).map_source
  change _ < x ∧ x < _
  constructor <;> linarith

lemma principal : IsPrincipalBundle G.{u} p :=
  ⟨pinv, fun b => let ⟨a, ha⟩ := cover b; ⟨chart a, ha, chart_equiv a⟩⟩

lemma universalP : IsUniversalPrincipalBundle G.{u} p := by
  refine ⟨Homeomorph.ulift.contractibleSpace, principal, ?_⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : ULift.{u} ℝ => (chart a.down).baseSet) (fun a => (chart a.down).open_baseSet)
    (fun b _ => let ⟨a, ha⟩ := cover b; mem_iUnion.mpr ⟨ULift.up a, ha⟩)
  exact ⟨ULift ℝ, fun a => chart a.down, ρ, fun a => chart_equiv a.down, hρ⟩

lemma cov : IsCoveringMap (p : E.{u} → B.{u}) :=
  IsFiberBundle.isCoveringMap (fun b => let ⟨a, ha⟩ := cover b; ⟨chart a, ha⟩)

def w : C(E.{u}, Q.{u}) := .const _ (orbitProjection G G 1)
def c : C(Q.{u}, B.{u}) := .const _ (p 0)

noncomputable def i : G.{u} ≃ₜ {x : E.{u} // p x = p 0} := by
  letI : DiscreteTopology {x : E.{u} // p x = p 0} := (cov (p 0)).discreteTopology_fiber
  refine Equiv.toHomeomorphOfDiscrete (Equiv.ofBijective
    (fun g : G => ⟨ULift.up (val g), ULift.ext _ _ (vc g)⟩)
    ⟨fun _ _ h => val_inj (congrArg (fun x => x.1.down) h), ?_⟩)
  rintro ⟨⟨x⟩, hx⟩
  exact ⟨⟨Multiplicative.ofAdd ⟨x, (QuotientAddGroup.eq_zero_iff _).mp (congrArg ULift.down hx)⟩⟩, rfl⟩

lemma i_val (x : G.{u}) : ((fiberInclusion i) x).down = val x := by
  unfold fiberInclusion i
  rfl

lemma classifies : IsClassifyingMap G.{u} p c := by
  let e : {x : E.{u} // p x = p 0} ≃ₜ {z : Q.{u} × E.{u} // c z.1 = p z.2} :=
    { toFun := fun x => ⟨(w 0, x), x.2.symm⟩
      invFun := fun z => ⟨z.1.2, z.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
      continuous_toFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨i.trans e, fun _ => Subsingleton.elim _ _, fun g x => ?_⟩
  change fiberInclusion i (g • x) = g • fiberInclusion i x
  apply ULift.ext
  rw [vsmul, i_val, i_val, smul_eq_mul, val_mul]

lemma real_pi (n : ℕ) (a : E.{u}) : Subsingleton (HomotopyGroup.Pi n E.{u} a) := by
  refine ⟨fun x y => Quotient.inductionOn₂ x y (fun f g => Quotient.sound ⟨?_⟩)⟩
  exact { toFun := fun z => ⟨(1 - (z.1 : ℝ)) * (f.1 z.2).down + (z.1 : ℝ) * (g.1 z.2).down⟩
          continuous_toFun := continuous_uliftUp.comp (by fun_prop)
          map_zero_left := by intro z; apply ULift.ext; simp
          map_one_left := by intro z; apply ULift.ext; simp
          prop' := by
            intro t z hz
            apply ULift.ext
            change (1 - (t : ℝ)) * (f.1 z).down + (t : ℝ) * (g.1 z).down = (f.1 z).down
            rw [f.2 z hz, g.2 z hz]
            ring }

lemma wweak : IsWeakHomotopyEquivalence w.{u} := by
  letI : ContractibleSpace E.{u} := Homeomorph.ulift.contractibleSpace
  haveI : Subsingleton (ZerothHomotopy Q.{u}) :=
    ⟨fun a b => Quotient.inductionOn₂ a b (fun x y => congrArg ZerothHomotopy.mk (Subsingleton.elim x y))⟩
  refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨.mk 0, Subsingleton.elim _ _⟩⟩, ?_⟩
  intro a n
  haveI := real_pi (n + 1) a
  haveI : Subsingleton (HomotopyGroup.Pi (n + 1) Q (w a)) :=
    ⟨fun x y => Quotient.inductionOn₂ x y (fun f g => congrArg (Quotient.mk _) (by subsingleton))⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨default, Subsingleton.elim _ _⟩⟩

lemma separate {R : Type v} [CommRing R] [Nontrivial R] {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
    {f g : C(X, X)} (x : X) (hne : f x ≠ g x) :
    (singularCohomology R 0).map (TopCat.ofHom f) ≠
      (singularCohomology R 0).map (TopCat.ofHom g) := by
  classical
  intro h
  let S := TopCat.toSSet.obj (TopCat.of X)
  let A : (ModuleCat.{max u v} R)ᵒᵖ := Opposite.op (ModuleCat.of R (ULift.{u} R))
  let a := (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x
  let f' := TopCat.toSSet.map (TopCat.ofHom f)
  let g' := TopCat.toSSet.map (TopCat.ofHom g)
  change SSet.homologyMap f' A 0 = SSet.homologyMap g' A 0 at h
  have hh (k : S ⟶ S) :
      (S.chainComplex A).liftCycles (S.ιChainComplex a) 0 (by simp) (by simp) ≫
        (S.chainComplex A).homologyπ 0 ≫ SSet.homologyMap k A 0 ≫ (S.homology₀Iso A).hom =
      Sigma.ι (fun _ : S.π₀ => A) (SSet.π₀.mk (k.app _ a)) := by
    rw [SSet.homologyMap, HomologicalComplex.homologyπ_naturality_assoc,
      ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
    simp only [SSet.ι_chainComplexMap_f, SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom]
  have he : SSet.π₀.mk (f'.app _ a) ≠ SSet.π₀.mk (g'.app _ a) := by
    intro he
    have he' := congrArg TopCat.zerothHomotopyEquiv.symm he
    simp only [TopCat.zerothHomotopyEquiv_symm_mk] at he'
    exact hne ((discrete_components X).1 (show ZerothHomotopy.mk (f x) = .mk (g x) from he'))
  let d : (∐ fun _ : S.π₀ => A) ⟶ A :=
    Sigma.desc (fun j => if j = SSet.π₀.mk (f'.app _ a) then 𝟙 A else 0)
  have hι := hh f'
  rw [h, hh g'] at hι
  have H := congrArg (fun k => k ≫ d) hι
  simp [d, Ne.symm he] at H
  exact (one_ne_zero (α := R)) (congrArg (fun k => (k.unop.hom ⟨1⟩).down) H.symm)

end OMA.P_mo_509046

open OMA.P_mo_509046

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509046.main) := by
  intro h
  let g : G := ⟨Multiplicative.ofAdd ⟨1, ⟨1, by simp⟩⟩⟩
  let γG : Path (0 : E) (g⁻¹ • 0) :=
    ⟨⟨fun t => ⟨-(t : ℝ)⟩, continuous_uliftUp.comp (by fun_prop)⟩,
      by apply ULift.ext; simp, by apply ULift.ext; change -(↑(1 : I) : ℝ) = -1 + 0; simp⟩
  let γ := γG.map p.continuous
  let L : C(I × G, E) := ⟨fun z => ⟨val z.2 - (z.1 : ℝ)⟩, continuous_uliftUp.comp
    (((continuous_of_discreteTopology (f := val)).comp continuous_snd).sub
      (continuous_subtype_val.comp continuous_fst))⟩
  let m := actionMap (X := G) g⁻¹
  have hp : IsHurewiczFibration p := by
    intro T _ f H H₀
    exact ⟨cov.liftHomotopy H f H₀, cov.liftHomotopy_zero H f H₀,
      congrFun (cov.liftHomotopy_lifts H f H₀)⟩
  have hr : (c.comp w).Homotopic p := ⟨{
    toFun := fun z => p ⟨(z.1 : ℝ) * z.2.down⟩
    continuous_toFun := p.continuous.comp (continuous_uliftUp.comp (by fun_prop))
    map_zero_left := by intro x; change p ⟨0 * x.down⟩ = p 0; rw [zero_mul]; rfl
    map_one_left := by intro x; change p ⟨1 * x.down⟩ = p x; rw [one_mul] }⟩
  have hl : (w.comp (fiberInclusion i)).Homotopic (orbitProjection G G) :=
    (show w.comp (fiberInclusion i) = orbitProjection G G by ext; exact Subsingleton.elim _ _)
      ▸ ContinuousMap.Homotopic.refl _
  have H := h G G E B E (discrete_components G)
    ⟨fun _ _ => Subsingleton.elim _ _, fun _ => ⟨tx, trivial, fun _ _ _ => rfl⟩⟩
    p universalP c classifies 0 p hp i w wweak hl hr (ULift ℤ) 0 g
    (γ.cast rfl (pinv g⁻¹ 0).symm) γG (fun _ => rfl) L
    (by intro x; apply ULift.ext; rw [i_val]; change val x - ↑(0 : I) = val x; simp)
    (by
      intro t x
      apply ULift.ext
      change (↑(val x - (t : ℝ)) : AddCircle (1 : ℝ)) = ↑(-(t : ℝ))
      rw [AddCircle.coe_sub, vc, zero_sub, AddCircle.coe_neg])
    m (by
      intro x
      apply ULift.ext
      rw [i_val]
      change val x - ↑(1 : I) = val (g⁻¹ • x)
      rw [smul_eq_mul, val_mul, val_inv, show val g = 1 from rfl]
      simp [sub_eq_add_neg, add_comm])
  apply separate (x := (1 : G)) _ H
  intro eq
  have hh := congrArg val eq
  change val (g • (1 : G)) = val (g⁻¹ • (1 : G)) at hh
  rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, val_inv, show val g = 1 from rfl] at hh
  norm_num at hh
