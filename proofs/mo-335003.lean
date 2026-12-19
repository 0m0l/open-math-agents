import OMAStatements.S_mo_335003

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology Order WithZero
universe v

namespace OMA.S_mo_335003

variable {k : Type v} [Field k]

section

open Polynomial IntermediateField Algebra

lemma ratFunc_top_ne_bottom : (⊤ : IntermediateField k (RatFunc k)) ≠ ⊥ := by
  intro h
  have hx : (RatFunc.X : RatFunc k) ∈ (⊤ : IntermediateField k (RatFunc k)) := trivial
  rw [h] at hx
  obtain ⟨c, hc⟩ := hx
  apply RatFunc.transcendental_X (K := k)
  rw [← hc]
  exact isAlgebraic_algebraMap (R := k) (A := RatFunc k) c

lemma adjoin_map_X (e : RatFunc k ≃ₐ[k] RatFunc k) :
    k⟮e RatFunc.X⟯ = ⊤ := by
  change k⟮e.toAlgHom RatFunc.X⟯ = ⊤
  rw [← Set.image_singleton, ← IntermediateField.adjoin_map _ _ e.toAlgHom, RatFunc.adjoin_X,
    ← AlgHom.fieldRange_eq_map]
  exact e.fieldRange_eq_top

lemma map_X_ne_const (e : RatFunc k ≃ₐ[k] RatFunc k) (r : k) :
    e RatFunc.X ≠ RatFunc.C r := by
  intro h
  apply RatFunc.transcendental_X (K := k)
  rw [show (RatFunc.X : RatFunc k) = RatFunc.C r from e.injective (h.trans (e.commutes r).symm)]
  exact isAlgebraic_algebraMap (R := k) (A := RatFunc k) _

/-- An automorphism sends the variable to a fractional linear function. -/
lemma frac_of_algEquiv (e : RatFunc k ≃ₐ[k] RatFunc k) :
    ∃ a b c d : k, (e RatFunc.X : RatFunc k) =
      (RatFunc.C a * RatFunc.X + RatFunc.C b) /
      (RatFunc.C c * RatFunc.X + RatFunc.C d) ∧
      RatFunc.C c * RatFunc.X + RatFunc.C d ≠ (0 : RatFunc k) := by
  let f := e RatFunc.X
  have h := f.finrank_eq_max_natDegree
  change _ = max f.num.natDegree f.denom.natDegree at h
  have ht := adjoin_map_X e
  have h' : Module.finrank (k⟮f⟯) (RatFunc k) = 1 := by
    rw [show k⟮f⟯ = ⊤ from ht]
    exact IntermediateField.finrank_top
  rw [h'] at h
  obtain ⟨a, b, hn⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    ((le_max_left _ _).trans h.symm.le)
  obtain ⟨c, d, hd⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    ((le_max_right _ _).trans h.symm.le)
  refine ⟨a, b, c, d, ?_, ?_⟩
  · simpa [hn, hd, RatFunc.algebraMap_eq_C] using (RatFunc.num_div_denom f).symm
  · have hden := RatFunc.algebraMap_ne_zero f.denom_ne_zero
    simpa [hd, RatFunc.algebraMap_eq_C] using hden

/-- Move a fixed point of the fractional linear transformation to infinity. -/
lemma an_affine_coordinate [IsAlgClosed k] (e : RatFunc k ≃ₐ[k] RatFunc k) :
    ∃ t : RatFunc k, k⟮t⟯ = ⊤ ∧
    ∃ a b : k, a ≠ 0 ∧ e t = RatFunc.C a * t + RatFunc.C b := by
  obtain ⟨a, b, c, d, he, hden⟩ := frac_of_algEquiv e
  have hconst (r : k) : e RatFunc.X ≠ RatFunc.C r := map_X_ne_const e r
  by_cases hc : c = 0
  · subst c
    simp at he hden
    have hd : d ≠ 0 := fun h ↦ hden (by simp [h])
    have ha : a ≠ 0 := by
      intro h
      apply hconst (b / d)
      simpa [h] using he
    refine ⟨RatFunc.X, RatFunc.adjoin_X, a / d, b / d, div_ne_zero ha hd, ?_⟩
    rw [he, add_div, map_div₀, map_div₀]
    ring
  · let q : k[X] := (Polynomial.C c * Polynomial.X + Polynomial.C d) * Polynomial.X -
        (Polynomial.C a * Polynomial.X + Polynomial.C b)
    have hq : q.degree ≠ 0 := by
      suffices q = Polynomial.C c * Polynomial.X ^ 2 +
          Polynomial.C (d - a) * Polynomial.X + Polynomial.C (-b) by
        rw [this, Polynomial.degree_quadratic hc]
        decide
      simp only [q, map_neg, map_sub]
      ring
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hq
    have hr' : (c * r + d) * r - (a * r + b) = 0 := by
      simpa [Polynomial.IsRoot, q] using hr
    let Xr : RatFunc k := RatFunc.X - RatFunc.C r
    have hXr : Xr ≠ 0 := by
      intro h
      apply RatFunc.transcendental_X (K := k)
      rw [sub_eq_zero.mp h]
      exact isAlgebraic_algebraMap (R := k) (A := RatFunc k) _
    let t : RatFunc k := Xr⁻¹
    have ht : k⟮t⟯ = ⊤ := by
      apply top_unique
      rw [← RatFunc.adjoin_X, adjoin_simple_le_iff]
      have hinv : t⁻¹ ∈ k⟮t⟯ := inv_mem (mem_adjoin_simple_self k t)
      have hrmem : RatFunc.C r ∈ k⟮t⟯ := IntermediateField.algebraMap_mem _ r
      simpa [t, Xr] using add_mem hinv hrmem
    have he' : e RatFunc.X - RatFunc.C r =
        RatFunc.C (a - r * c) * Xr / (RatFunc.C c * RatFunc.X + RatFunc.C d) := by
      have hr'' := congrArg (RatFunc.C (K := k)) hr'
      simp only [map_sub, map_mul, map_add, map_zero] at hr''
      rw [he, div_sub' hden, div_left_inj' hden]
      dsimp [Xr]
      simp only [map_sub, map_mul]
      linear_combination -hr''
    have hLinear : a - r * c ≠ 0 := by
      intro h
      exact hconst r (sub_eq_zero.mp (by simpa [h] using he'))
    have het : e t = RatFunc.C ((c * r + d) / (a - r * c)) * t +
        RatFunc.C (c / (a - r * c)) := by
      have hLinear' : (RatFunc.C (a - r * c) : RatFunc k) ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr hLinear
      simp only [t, map_inv₀, Xr, map_sub, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
      simp only [RatFunc.algebraMap_eq_C]
      rw [he', inv_div, map_div₀, map_div₀, map_add, map_mul]
      dsimp [Xr] at hXr ⊢
      field_simp
      ring
    have hscale : (c * r + d) / (a - r * c) ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul, zero_add] at het
      have ht' : t = RatFunc.C (c / (a - r * c)) :=
        e.injective (het.trans (e.commutes _).symm)
      have hmem : t ∈ (⊥ : IntermediateField k (RatFunc k)) := ⟨_, ht'.symm⟩
      have hbot := IntermediateField.adjoin_simple_eq_bot_iff.mpr hmem
      rw [ht] at hbot
      exact ratFunc_top_ne_bottom hbot
    exact ⟨t, ht, _, _, hscale, het⟩


lemma inftyValuation_affine [DecidableEq (RatFunc k)] (e : RatFunc k ≃ₐ[k] RatFunc k)
    {a b : k} (ha : a ≠ 0) (he : e RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b)
    (f : RatFunc k) : RatFunc.inftyValuation k (e f) = RatFunc.inftyValuation k f := by
  by_cases hf : f = 0
  · simp [hf]
  let q : k[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hq : q.natDegree = 1 := Polynomial.natDegree_linear ha
  have heval (p : k[X]) :
      e (algebraMap k[X] (RatFunc k) p) =
        algebraMap k[X] (RatFunc k) (p.comp q) := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algHom_apply,
      ← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_comp, he]
    simp [q]
  have hdegree (p : k[X]) (hp : p ≠ 0) :
      RatFunc.inftyValuation k (e (algebraMap k[X] (RatFunc k) p)) =
        RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) p) := by
    rw [heval, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply,
      RatFunc.inftyValuation.polynomial, RatFunc.inftyValuation.polynomial _ hp,
      Polynomial.natDegree_comp, hq, Nat.mul_one]
    intro h
    have h' := (Polynomial.comp_eq_zero_iff.mp h).resolve_left hp
    have hd : q.natDegree = 0 := by rw [h'.2, Polynomial.natDegree_C]
    omega
  nth_rw 1 2 [← RatFunc.num_div_denom f]
  rw [map_div₀, map_div₀, map_div₀, hdegree _ (RatFunc.num_ne_zero hf),
    hdegree _ f.denom_ne_zero]

lemma invariant_valuation [IsAlgClosed k] (e : RatFunc k ≃ₐ[k] RatFunc k) :
    ∃ v : Valuation (RatFunc k) ℤᵐ⁰,
      (∀ c : k, v (algebraMap k (RatFunc k) c) ≤ 1) ∧
      (∃ f, ¬ v f ≤ 1) ∧ ∀ f, v (e f) = v f := by
  classical
  obtain ⟨t, ht, a, b, ha, he⟩ := an_affine_coordinate e
  have ht' : Transcendental k t := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨c, rfl⟩
    have h := IntermediateField.adjoin_simple_eq_bot_iff.mpr
      (show RatFunc.C c ∈ (⊥ : IntermediateField k (RatFunc k)) from ⟨c, rfl⟩)
    exact ratFunc_top_ne_bottom (ht.symm.trans h)
  let g := (RatFunc.algEquivOfTranscendental t ht').trans
    ((IntermediateField.equivOfEq ht).trans IntermediateField.topEquiv)
  have hg : g RatFunc.X = t := by
    simp [g, RatFunc.algEquivOfTranscendental_X]
  let e' := (g.trans e).trans g.symm
  have he' : e' RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b := by
    change g.symm (e (g RatFunc.X)) = _
    rw [hg, he, ← hg]
    simp [← RatFunc.algebraMap_eq_C]
  refine ⟨(RatFunc.inftyValuation k).comap g.symm.toRingHom, ?_, ?_, ?_⟩
  · intro c
    change RatFunc.inftyValuation k (g.symm (algebraMap k (RatFunc k) c)) ≤ 1
    rw [AlgEquiv.commutes, RatFunc.algebraMap_eq_C]
    by_cases hc : c = 0 <;> simp [hc]
  · refine ⟨g RatFunc.X, ?_⟩
    change ¬ RatFunc.inftyValuation k (g.symm (g RatFunc.X)) ≤ 1
    rw [AlgEquiv.symm_apply_apply, RatFunc.inftyValuation.X]
    have h : WithZero.exp (0 : ℤ) < WithZero.exp 1 := WithZero.exp_lt_exp.mpr (by decide)
    simpa using h.not_ge
  · intro f
    change RatFunc.inftyValuation k (g.symm (e f)) = RatFunc.inftyValuation k (g.symm f)
    have h := inftyValuation_affine e' ha he' (g.symm f)
    simpa [e'] using h

end

open MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable abbrev genericInclusion (X : Scheme.{v}) [IsIntegral X] :
    Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)

lemma functionFieldBase_spec {X : Scheme.{v}} [IsIntegral X]
    (p : X ⟶ FieldSpec k) :
    Spec.map (CommRingCat.ofHom (functionFieldBase p)) = genericInclusion X ≫ p :=
  Spec.map_preimage _

noncomputable def genericMap {X Y : Scheme.{v}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (h : f (genericPoint X) = genericPoint Y) :
    Y.functionField ⟶ X.functionField :=
  (Y.presheaf.stalkCongr (by rw [h] : Inseparable (genericPoint Y) (f (genericPoint X)))).hom ≫ f.stalkMap (genericPoint X)

lemma genericMap_spec {X Y : Scheme.{v}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (h : f (genericPoint X) = genericPoint Y) :
    Spec.map (genericMap f h) ≫ genericInclusion Y = genericInclusion X ≫ f := by
  rw [genericMap, Spec.map_comp, Category.assoc]
  have hg :
      Spec.map (Y.presheaf.stalkCongr (by rw [h] : Inseparable (genericPoint Y) (f (genericPoint X)))).hom ≫ genericInclusion Y =
        Y.fromSpecStalk (f (genericPoint X)) := by
    simp only [TopCat.Presheaf.stalkCongr_hom]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
  rw [hg, Scheme.SpecMap_stalkMap_fromSpecStalk]

lemma genericMap_base {X Y : Scheme.{v}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (h : f (genericPoint X) = genericPoint Y)
    (pX : X ⟶ FieldSpec k) (pY : Y ⟶ FieldSpec k) (hf : f ≫ pY = pX) (c : k) :
    genericMap f h (functionFieldBase pY c) = functionFieldBase pX c := by
  suffices (CommRingCat.ofHom (functionFieldBase pY)) ≫ genericMap f h =
      (CommRingCat.ofHom (functionFieldBase pX)) by
    exact ConcreteCategory.congr_hom this c
  apply Spec.map_injective
  rw [Spec.map_comp, functionFieldBase_spec, functionFieldBase_spec,
    ← Category.assoc, genericMap_spec, Category.assoc, hf]

lemma closedPoint_of_ne_generic {X : Scheme.{v}} [IsIntegral X]
    (hdim : topologicalKrullDim X = 1) {x : X} (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  by_contra hc
  have hlt₁ : closure ({x} : Set X) ⊂ Set.univ := by
    refine Set.ssubset_univ_iff.mpr ?_
    exact fun e ↦ hx ((isGenericPoint_def.mpr e).eq (genericPoint_spec X))
  have hlt₀ : ∃ y ∈ closure ({x} : Set X), y ≠ x := by
    by_contra! H
    apply hc
    have he : closure ({x} : Set X) = {x} :=
      Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (H y hy)) subset_closure
    rw [← he]
    exact isClosed_closure
  obtain ⟨y, hy, hyx⟩ := hlt₀
  let A : IrreducibleCloseds X := ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  let B : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  let C : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hAB : A < B := by
    change closure ({y} : Set X) ⊂ closure {x}
    apply lt_of_le_of_ne (closure_minimal (by simpa using hy) isClosed_closure)
    intro h
    exact hyx (isGenericPoint_closure.eq (h ▸ isGenericPoint_closure))
  have hBC : B < C := hlt₁
  let p : LTSeries (IrreducibleCloseds X) :=
    ((RelSeries.singleton _ A).snoc B (by simpa using hAB)).snoc C (by simpa using hBC)
  have hp := LTSeries.length_le_krullDim p
  change (2 : WithBot ℕ∞) ≤ topologicalKrullDim X at hp
  rw [hdim] at hp
  norm_num at hp

lemma exists_nonidentity [IsAlgClosed k] {E : Scheme.{v}} [IsIntegral E]
    (p : E ⟶ FieldSpec k) [IsProper p] [GrpObj (Over.mk p)]
    (hdim : topologicalKrullDim E = 1) :
    ∃ a : 𝟙_ (Over (FieldSpec k)) ⟶ Over.mk p, a ≠ η[Over.mk p] := by
  let idPt := (η[Over.mk p]).left (IsLocalRing.closedPoint k)
  have hclosed : IsClosed ({idPt} : Set E) := by
    exact ((pointEquivClosedPoint p)
      ⟨(η[Over.mk p]).left, Over.w (η[Over.mk p])⟩).2
  have hnon : ({idPt}ᶜ : Set E).Nonempty := by
    by_contra h
    have he (x : E) : x = idPt := by
      by_contra hx
      exact h ⟨x, hx⟩
    have : Subsingleton E := ⟨fun x y ↦ (he x).trans (he y).symm⟩
    have hzero := topologicalKrullDim_zero_of_discreteTopology E
    rw [hdim] at hzero
    norm_num at hzero
  have : JacobsonSpace E := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hnon hclosed.isOpen_compl.isLocallyClosed
  refine ⟨Over.homMk (pointOfClosedPoint p x hxc) (pointOfClosedPoint_comp p x hxc), ?_⟩
  intro h
  apply hx
  change x = idPt
  have hpt := congrArg (fun f : 𝟙_ (Over (FieldSpec k)) ⟶ Over.mk p ↦
    f.left (IsLocalRing.closedPoint k)) h
  exact (pointOfClosedPoint_apply p x hxc _).symm.trans hpt

lemma rightTranslation_no_fixed [IsAlgClosed k] {E : Scheme.{v}}
    (p : E ⟶ FieldSpec k) [IsProper p] [GrpObj (Over.mk p)]
    {a : 𝟙_ (Over (FieldSpec k)) ⟶ Over.mk p} (ha : a ≠ η[Over.mk p]) {z : E}
    (hz : IsClosed ({z} : Set E)) : (GrpObj.mulRight a).hom.left z ≠ z := by
  intro h
  let b : 𝟙_ (Over (FieldSpec k)) ⟶ Over.mk p :=
    Over.homMk (pointOfClosedPoint p z hz) (pointOfClosedPoint_comp p z hz)
  have hEq : b ≫ (GrpObj.mulRight a).hom = b := by
    ext1
    refine ext_of_apply_closedPoint_eq p (Over.w _) (Over.w _) ?_
    change (GrpObj.mulRight a).hom.left (pointOfClosedPoint p z hz (IsLocalRing.closedPoint k)) =
      pointOfClosedPoint p z hz (IsLocalRing.closedPoint k)
    have hb : pointOfClosedPoint p z hz (IsLocalRing.closedPoint (CommRingCat.of k)) = z :=
      pointOfClosedPoint_apply p z hz _
    exact (congrArg (GrpObj.mulRight a).hom.left hb).trans (h.trans hb.symm)
  apply ha
  have hmul : b * a = b := by
    rw [Hom.mul_def]
    rw [GrpObj.mulRight, ← Category.assoc, comp_lift] at hEq
    simpa using hEq
  exact mul_left_cancel (show b * a = b * 1 by simpa using hmul)


/-- An invariant nontrivial valuation has a closed fixed centre on a proper curve. -/
lemma center_fixed [IsAlgClosed k] {E : Scheme.{v}} [IsIntegral E]
    (p : E ⟶ FieldSpec k) [IsProper p]
    (hdim : topologicalKrullDim E = 1)
    (g : E ⟶ E) (hg : g ≫ p = p)
    (σ : E.functionField ≃+* E.functionField)
    (hj : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ genericInclusion E =
      genericInclusion E ≫ g)
    (hσ : ∀ c, σ (functionFieldBase p c) = functionFieldBase p c)
    (v : Valuation E.functionField ℤᵐ⁰)
    (hv : ∀ c, v (functionFieldBase p c) ≤ 1)
    (hvNontrivial : ∃ f, ¬ v f ≤ 1)
    (hInv : ∀ f, v (σ f) = v f) :
    ∃ x : E, IsClosed ({x} : Set E) ∧ g x = x := by
  let F := E.functionField
  let R := v.integer
  let a : CommRingCat.of R ⟶ F := CommRingCat.ofHom (algebraMap R F)
  let b : CommRingCat.of k ⟶ CommRingCat.of R :=
    CommRingCat.ofHom <| (functionFieldBase p).codRestrict v.integer hv
  let d : F ⟶ F := CommRingCat.ofHom σ.toRingHom
  let τ : R →+* R := (σ.toRingHom.comp (algebraMap R F)).codRestrict v.integer
    (by intro x; change v (σ x.val) ≤ 1; rw [hInv]; exact x.property)
  have hsurj : Function.Surjective τ := by
    intro x
    have hx : v (σ.symm x.val) ≤ 1 := by
      rw [← hInv (σ.symm x.val), σ.apply_symm_apply]
      exact x.property
    refine ⟨⟨σ.symm x.val, hx⟩, Subtype.ext ?_⟩
    exact σ.apply_symm_apply x.val
  have hLocal : IsLocalHom τ := hsurj.isLocalHom
  let dR : CommRingCat.of R ⟶ CommRingCat.of R := CommRingCat.ofHom τ
  have hcompat : Spec.map a ≫ Spec.map dR = Spec.map d ≫ Spec.map a := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hbase : Spec.map dR ≫ Spec.map b = Spec.map b := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext c
    change σ (functionFieldBase p c) = functionFieldBase p c
    exact hσ c
  have hstruct : Spec.map (b ≫ a) = genericInclusion E ≫ p :=
    functionFieldBase_spec p
  let square : ValuativeCommSq p := {
    R := R
    K := F
    i₁ := genericInclusion E
    i₂ := Spec.map b
    commSq := ⟨by rw [← Spec.map_comp]; exact hstruct.symm⟩ }
  have hp : UniversallyClosed p := inferInstance
  have hExist : ValuativeCriterion.Existence p := by
    rw [UniversallyClosed.eq_valuativeCriterion] at hp
    exact hp.1
  obtain ⟨⟨l, hl, hlBase⟩⟩ := (hExist square).exists_lift
  change Spec.map a ≫ l = genericInclusion E at hl
  change l ≫ p = Spec.map b at hlBase
  let square' : ValuativeCommSq p := {
    R := R
    K := F
    i₁ := genericInclusion E ≫ g
    i₂ := Spec.map b
    commSq := ⟨by rw [Category.assoc, hg, ← Spec.map_comp]; exact hstruct.symm⟩ }
  let L₁ : square'.commSq.LiftStruct := {
    l := l ≫ g
    fac_left := by change Spec.map a ≫ l ≫ g = _; rw [← Category.assoc, hl]
    fac_right := by change (l ≫ g) ≫ p = _; rw [Category.assoc, hg, hlBase] }
  let L₂ : square'.commSq.LiftStruct := {
    l := Spec.map dR ≫ l
    fac_left := by
      change Spec.map a ≫ Spec.map dR ≫ l = _
      rw [← Category.assoc, hcompat, Category.assoc, hl]
      exact hj
    fac_right := by change (Spec.map dR ≫ l) ≫ p = _
                    rw [Category.assoc, hlBase, hbase] }
  have hL : L₁ = L₂ := (IsSeparated.valuativeCriterion p square').elim _ _
  have hf : l ≫ g = Spec.map dR ≫ l := congrArg CommSq.LiftStruct.l hL
  let x := l (IsLocalRing.closedPoint R)
  have hdClosed : Spec.map dR (IsLocalRing.closedPoint R) = IsLocalRing.closedPoint R :=
    IsLocalRing.comap_closedPoint τ
  have hxFixed : g x = x := by
    have hh := congrArg (fun m : Spec (CommRingCat.of R) ⟶ E ↦
      m (IsLocalRing.closedPoint R)) hf
    change g x = l (Spec.map dR (IsLocalRing.closedPoint R)) at hh
    rwa [hdClosed] at hh
  have hxNotGeneric : x ≠ genericPoint E := by
    intro h
    let m : F ⟶ CommRingCat.of R :=
      (E.presheaf.stalkCongr (by rw [h] : Inseparable (genericPoint E) x)).hom ≫ Scheme.stalkClosedPointTo l
    have hm : Spec.map m ≫ genericInclusion E = l := by
      have haux :
          Spec.map (E.presheaf.stalkCongr (by rw [h] : Inseparable (genericPoint E) x)).hom ≫
            genericInclusion E = E.fromSpecStalk x := by
        simp only [TopCat.Presheaf.stalkCongr_hom]
        exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
      rw [Spec.map_comp, Category.assoc, haux, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    have hma : m ≫ a = 𝟙 F := by
      apply Spec.map_injective
      rw [← cancel_mono (genericInclusion E), Spec.map_comp, Category.assoc,
        hm, hl, Spec.map_id, Category.id_comp]
    obtain ⟨f, hf⟩ := hvNontrivial
    apply hf
    have e : (m f).val = f := ConcreteCategory.congr_hom hma f
    exact e ▸ (m f).property
  exact ⟨x, closedPoint_of_ne_generic hdim hxNotGeneric, hxFixed⟩

lemma not_rational_group [IsAlgClosed k] {E : Scheme.{v}} [IsIntegral E]
    (p : E ⟶ FieldSpec k) [IsProper p] [GrpObj (Over.mk p)]
    (hdim : topologicalKrullDim E = 1) :
    ¬ ∃ e : E.functionField ≃+* RatFunc k,
      ∀ c, e (functionFieldBase p c) = algebraMap k (RatFunc k) c := by
  rintro ⟨e, he⟩
  obtain ⟨a, ha⟩ := exists_nonidentity p hdim
  let T := GrpObj.mulRight a
  let g : E ⟶ E := T.hom.left
  have hg : g ≫ p = p := Over.w T.hom
  have : IsIso g := (Over.forget _).map_isIso T.hom
  have hη : g (genericPoint E) = genericPoint E := genericPoint_eq_of_isOpenImmersion g
  have hmIso : IsIso (genericMap g hη) := by unfold genericMap; infer_instance
  let σ := (asIso (genericMap g hη)).commRingCatIsoToRingEquiv
  have hj : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ genericInclusion E =
      genericInclusion E ≫ g := genericMap_spec g hη
  have hσ (c : k) : σ (functionFieldBase p c) = functionFieldBase p c :=
    genericMap_base g hη p p hg c
  have heInv (c : k) : e.symm (algebraMap k (RatFunc k) c) = functionFieldBase p c :=
    e.symm_apply_eq.mpr (he c).symm
  let s : RatFunc k ≃ₐ[k] RatFunc k := {
    toRingEquiv := (e.symm.trans σ).trans e
    commutes' := fun c ↦ by change e (σ (e.symm _)) = _; rw [heInv, hσ, he] }
  obtain ⟨v, hv, hvNontrivial, hInv⟩ := invariant_valuation s
  let ve : Valuation E.functionField ℤᵐ⁰ := v.comap e.toRingHom
  have hve (c : k) : ve (functionFieldBase p c) ≤ 1 := by
    change v (e (functionFieldBase p c)) ≤ 1
    rw [he]
    exact hv c
  have hveNontrivial : ∃ f, ¬ ve f ≤ 1 := by
    obtain ⟨f, hf⟩ := hvNontrivial
    refine ⟨e.symm f, ?_⟩
    change ¬ v (e (e.symm f)) ≤ 1
    rwa [e.apply_symm_apply]
  have hveInv (f : E.functionField) : ve (σ f) = ve f := by
    change v (e (σ f)) = v (e f)
    simpa [s] using hInv (e f)
  obtain ⟨x, hx, hxFixed⟩ := center_fixed p hdim g hg σ hj hσ ve hve hveNontrivial hveInv
  exact rightTranslation_no_fixed p ha hx hxFixed

lemma not_closed_generic {X : Scheme.{v}} [IsIntegral X] (hdim : topologicalKrullDim X = 1) :
    ¬ IsClosed ({genericPoint X} : Set X) := by
  intro h
  have he : ({genericPoint X} : Set X) = Set.univ :=
    h.closure_eq.symm.trans (genericPoint_closure X)
  have : Subsingleton X := ⟨fun x y ↦ by
    have hx : x ∈ ({genericPoint X} : Set X) := he ▸ Set.mem_univ x
    have hy : y ∈ ({genericPoint X} : Set X) := he ▸ Set.mem_univ y
    exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm⟩
  have hzero := topologicalKrullDim_zero_of_discreteTopology X
  rw [hdim] at hzero
  norm_num at hzero

/-- A dominant projection of a rational curve would make the target rational by Lüroth. -/
lemma no_generic_image [IsAlgClosed k] {C E : Scheme.{v}} [IsIntegral C] [IsIntegral E]
    (p : E ⟶ FieldSpec k) [IsProper p]
    (q : C ⟶ FieldSpec k) (f : C ⟶ E) (hf : f ≫ p = q)
    (hdim : topologicalKrullDim E = 1)
    (hNotRational : ¬ ∃ e : E.functionField ≃+* RatFunc k,
      ∀ c, e (functionFieldBase p c) = algebraMap k (RatFunc k) c)
    (r : C.functionField ≃+* RatFunc k)
    (hr : ∀ c, r (functionFieldBase q c) = algebraMap k (RatFunc k) c) :
    f (genericPoint C) ≠ genericPoint E := by
  intro h
  let : Algebra k E.functionField := (functionFieldBase p).toAlgebra
  let b : E.functionField →ₐ[k] RatFunc k := {
    toRingHom := r.toRingHom.comp (genericMap f h).hom
    commutes' := fun c ↦ by
      change r (genericMap f h (functionFieldBase p c)) = _
      rw [genericMap_base f h q p hf c, hr] }
  let B := b.fieldRange
  have hB : B ≠ ⊥ := by
    intro hbot
    have hsurj : Function.Surjective (functionFieldBase p) := by
      intro a
      have ha : b a ∈ B := ⟨a, rfl⟩
      rw [hbot] at ha
      obtain ⟨c, hc⟩ := ha
      exact ⟨c, b.injective ((b.commutes c).trans hc)⟩
    let s := RingEquiv.ofBijective (functionFieldBase p) ⟨(functionFieldBase p).injective, hsurj⟩
    let t : FieldSpec k ⟶ E := Spec.map (CommRingCat.ofHom s.symm.toRingHom) ≫ genericInclusion E
    have ht : t ≫ p = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom s.symm.toRingHom) ≫ genericInclusion E ≫ p = _
      rw [← functionFieldBase_spec, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (s.symm.toRingHom.comp s.toRingHom)) = _
      simp
    have hpt : t (IsLocalRing.closedPoint k) = genericPoint E := by
      change genericInclusion E (Spec.map _ _) = _
      have hpoint : Spec.map (CommRingCat.ofHom s.symm.toRingHom)
          (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint E.functionField :=
        Subsingleton.elim (α := PrimeSpectrum E.functionField) _ _
      exact (congrArg (genericInclusion E) hpoint).trans Scheme.fromSpecStalk_closedPoint
    have hc := ((pointEquivClosedPoint p) ⟨t, ht⟩).2
    exact not_closed_generic hdim (hpt ▸ hc)
  let e := (AlgEquiv.ofInjective b b.injective).trans (RatFunc.Luroth.algEquiv hB).symm
  exact hNotRational ⟨e.toRingEquiv, fun c ↦ e.commutes c⟩

lemma closedImmersion_surj_of_dim_one {C F : Scheme.{v}} [IsIntegral C] [IsIntegral F]
    (hc : topologicalKrullDim C = 1) (hf : topologicalKrullDim F = 1)
    (i : C ⟶ F) [IsClosedImmersion i] : Function.Surjective i := by
  by_contra hi
  have hne : i (genericPoint C) ≠ genericPoint F := by
    intro h
    apply hi
    intro y
    have hs := (genericPoint_specializes y).mem_closed
      i.isClosedEmbedding.isClosed_range (h ▸ Set.mem_range_self (genericPoint C))
    exact hs
  have hclosed := closedPoint_of_ne_generic hf hne
  apply not_closed_generic hc
  have : ({genericPoint C} : Set C) = i ⁻¹' {i (genericPoint C)} := by
    ext x
    exact Set.mem_singleton_iff.trans (Set.mem_singleton_iff.trans i.isClosedEmbedding.injective.eq_iff).symm
  rw [this]
  exact hclosed.preimage i.continuous

lemma fibreIso {S E P : Scheme.{v}}
    (π : S ⟶ E) (p : E ⟶ FieldSpec k) (q : P ⟶ FieldSpec k)
    (hBundle : IsProjectiveLineBundle π p q)
    (y : FieldSpec k ⟶ E) (hy : y ≫ p = 𝟙 _) :
    ∃ e : pullback π y ≅ P, e.hom ≫ q = pullback.snd π y := by
  classical
  obtain ⟨U, hU, φ, hφ⟩ := hBundle (y (IsLocalRing.closedPoint k))
  have hsub : Set.range y ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint k :=
      Subsingleton.elim (α := PrimeSpectrum k) _ _
    rw [hx, Scheme.Opens.range_ι]
    exact hU
  let z : FieldSpec k ⟶ U := IsOpenImmersion.lift U.ι y hsub
  have hz : z ≫ U.ι = y := IsOpenImmersion.lift_fac _ _ _
  have hLeft := (IsPullback.of_hasPullback (π ∣_ U) z).flip
  have hS := hLeft.paste_vert (isPullback_morphismRestrict π U)
  have hP := hLeft.paste_vert hφ
  rw [hz] at hS
  rw [← Category.assoc, hz, hy] at hP
  refine ⟨hS.flip.isoPullback.symm ≪≫ hP.flip.isoPullback ≪≫
    asIso (pullback.fst q (𝟙 _)), ?_⟩
  have hid : pullback.fst q (𝟙 _) ≫ q = pullback.snd q (𝟙 _) := by
    simpa only [Category.comp_id] using (pullback.condition (f := q) (g := 𝟙 _))
  simp only [Iso.trans_hom, Category.assoc, Iso.symm_hom, asIso_hom]
  rw [hid, hP.flip.isoPullback_hom_snd, hS.flip.isoPullback_inv_snd]

lemma fibre_is_subcurve [IsAlgClosed k] {S E P : Scheme.{v}}
    (π : S ⟶ E) (p : E ⟶ FieldSpec k) (q : P ⟶ FieldSpec k)
    (hBundle : IsProjectiveLineBundle π p q) (hP : IsRationalCurve q)
    (Z : Set S) (h : IsClosedFibre π p Z) : IsRationalSubcurve (π ≫ p) Z := by
  obtain ⟨y, hy, hZ⟩ := h
  have : IsClosedImmersion y := isClosedImmersion_of_comp_eq_id p y hy
  obtain ⟨e, he⟩ := fibreIso π p q hBundle y hy
  let i := e.inv ≫ pullback.fst π y
  refine ⟨P, i, by dsimp [i]; infer_instance, ?_, ?_⟩
  · have heq : i ≫ π ≫ p = q := by
      dsimp only [i]
      rw [Category.assoc, ← Category.assoc (pullback.fst π y), pullback.condition,
        Category.assoc, hy, Category.comp_id, ← he, Iso.inv_hom_id_assoc]
    rw [heq]
    exact hP
  · change Set.range (pullback.fst π y ∘ e.inv) = Z
    have hg : Function.Surjective e.inv := e.inv.homeomorph.surjective
    rw [Set.range_comp, hg.range_eq, Set.image_univ, hZ]

lemma subcurve_is_fibre [IsAlgClosed k] {S E P : Scheme.{v}} [IsIntegral E]
    (π : S ⟶ E) (p : E ⟶ FieldSpec k) [IsProper p] (q : P ⟶ FieldSpec k)
    [IsProper (π ≫ p)] [GrpObj (Over.mk p)]
    (hE : topologicalKrullDim E = 1) (hBundle : IsProjectiveLineBundle π p q)
    (hP : IsRationalCurve q)
    (Z : Set S) (h : IsRationalSubcurve (π ≫ p) Z) : IsClosedFibre π p Z := by
  obtain ⟨C, i, hi, hC, rfl⟩ := h
  obtain ⟨hInt, hdim, r, hr⟩ := hC
  obtain ⟨hIntP, hdimP, _⟩ := hP
  let f := i ≫ π
  have hF (c : k) : r (functionFieldBase (f ≫ p) c) = algebraMap k (RatFunc k) c := by
    simpa only [f, Category.assoc] using hr c
  let x := f (genericPoint C)
  have hx : IsClosed ({x} : Set E) :=
    closedPoint_of_ne_generic hE (no_generic_image p (f ≫ p) f rfl hE (not_rational_group p hE) r hF)
  let y : FieldSpec k ⟶ E := pointOfClosedPoint p x hx
  have hy : y ≫ p = 𝟙 _ := pointOfClosedPoint_comp p x hx
  have hcomp : f = (f ≫ p) ≫ y := by
    have : LocallyOfFiniteType (f ≫ p) := by
      simp only [f, Category.assoc]
      infer_instance
    refine ext_of_apply_eq p Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ ?_
    · intro w _ _
      have hw' := ((genericPoint_specializes w).map f.continuous).mem_closed hx
        (show f (genericPoint C) ∈ ({x} : Set E) from rfl)
      have hw : f w = x := Set.mem_singleton_iff.mp hw'
      change f w = y ((f ≫ p) w)
      exact hw.trans (pointOfClosedPoint_apply p x hx _).symm
    · change f ≫ p = ((f ≫ p) ≫ y) ≫ p
      rw [Category.assoc (f ≫ p), hy, Category.comp_id]
  let j : C ⟶ pullback π y := pullback.lift i (f ≫ p) hcomp
  have : IsClosedImmersion y := isClosedImmersion_of_comp_eq_id p y hy
  have hj : j ≫ pullback.fst π y = i := pullback.lift_fst _ _ _
  have : IsClosedImmersion (j ≫ pullback.fst π y) := by rwa [hj]
  have : IsClosedImmersion j := IsClosedImmersion.of_comp_isClosedImmersion j (pullback.fst π y)
  obtain ⟨e, _⟩ := fibreIso π p q hBundle y hy
  have : IsIntegral (pullback π y) := IsIntegral.of_isIso e.inv
  have hdimF : topologicalKrullDim (pullback π y : Scheme.{v}) = 1 :=
    (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans hdimP
  have hjRange : Set.range j = Set.univ := (closedImmersion_surj_of_dim_one hdim hdimF j).range_eq
  refine ⟨y, hy, ?_⟩
  rw [← hj]
  change Set.range (pullback.fst π y) = Set.range (pullback.fst π y ∘ j)
  rw [Set.range_comp, hjRange, Set.image_univ]

end OMA.S_mo_335003

open OMA.S_mo_335003

theorem OMA.solution : type_of% @OMA.S_mo_335003.main := by
  intro k _ _ S E P π p q _ _ _ _ hE hP hBundle Z
  obtain ⟨_, hdim, _, _, group, _⟩ := hE
  let : GrpObj (Over.mk p) := group
  exact ⟨subcurve_is_fibre π p q hdim hBundle hP.1 Z,
    fibre_is_subcurve π p q hBundle hP.1 Z⟩
