import OMAStatements.S_mo_82507

open CategoryTheory CategoryTheory.Limits Filter Topology Set
open scoped Topology

namespace OMA.Mo82507
universe u

abbrev Index := ULift.{u} ℕ
abbrev Seq := OnePoint (Index.{u})
abbrev Source := Seq.{u} ⊕ (Index.{u} × Seq.{u})
inductive Base where
  | limitPoint : Seq.{u} → Base
  | leaf : Index.{u} → Base

open Base (limitPoint leaf)
def branch (n : Index.{u}) : Seq.{u} → Base.{u} :=
  OnePoint.rec (limitPoint (n : Seq.{u})) leaf

@[simp] theorem branch_infty (n : Index.{u}) : branch n OnePoint.infty = limitPoint (n : Seq.{u}) :=
  rfl

@[simp] theorem branch_coe (n k : Index.{u}) : branch n (k : Seq.{u}) = leaf k := rfl

def quotientMap : Source.{u} → Base.{u}
  | Sum.inl k => limitPoint k
  | Sum.inr (n, k) => branch n k

instance baseTopology : TopologicalSpace Base.{u} :=
  TopologicalSpace.coinduced quotientMap inferInstance

theorem quotient_surjective : Function.Surjective (quotientMap : Source.{u} → Base.{u}) := by
  intro x
  cases x with
  | limitPoint k => exact ⟨Sum.inl k, rfl⟩
  | leaf n => exact ⟨Sum.inr (⟨0⟩, (n : Seq.{u})), rfl⟩

theorem quotient_isQuotient : IsQuotientMap (quotientMap : Source.{u} → Base.{u}) :=
  ⟨⟨rfl⟩, quotient_surjective⟩

theorem limitPoint_continuous : Continuous (limitPoint : Seq.{u} → Base.{u}) :=
  quotient_isQuotient.continuous.comp continuous_inl

theorem branch_continuous (n : Index.{u}) : Continuous (branch n) :=
  quotient_isQuotient.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))

theorem base_open (s : Set Base.{u}) :
    IsOpen s ↔ IsOpen (limitPoint ⁻¹' s) ∧ ∀ n : Index.{u}, IsOpen (branch n ⁻¹' s) := by
  rw [show IsOpen s ↔ IsOpen (quotientMap ⁻¹' s) from isOpen_coinduced, isOpen_sum_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h n
    exact h.preimage (continuous_const.prodMk continuous_id)
  · intro h
    have hopen := isOpen_iUnion (fun n : Index.{u} =>
      (isOpen_discrete ({n} : Set Index.{u})).prod (h n))
    convert hopen using 1
    ext ⟨n, k⟩
    simp [quotientMap]

theorem open_coe_singleton (n : Index.{u}) : IsOpen ({(n : Seq.{u})} : Set Seq.{u}) := by
  rw [← Set.image_singleton]
  exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)

theorem leaf_clopen (n : Index.{u}) : IsClopen ({leaf n} : Set Base.{u}) := by
  have hl : limitPoint ⁻¹' ({leaf n} : Set Base.{u}) = ∅ := by
    ext k
    simp
  have hb (m : Index.{u}) : branch m ⁻¹' ({leaf n} : Set Base.{u}) = {(n : Seq.{u})} := by
    ext k
    induction k using OnePoint.rec with
    | infty => simp [Ne.symm (OnePoint.coe_ne_infty n)]
    | coe k => simp [OnePoint.coe_injective.eq_iff]
  constructor
  · rw [← isOpen_compl_iff, base_open]
    simp only [preimage_compl, hl, hb, compl_empty]
    exact ⟨isOpen_univ, fun _ => isClosed_singleton.isOpen_compl⟩
  · rw [base_open, hl]
    simp only [hb]
    exact ⟨isOpen_empty, fun _ => open_coe_singleton n⟩

theorem extended_open {s : Set Seq.{u}} (hs : IsOpen s) :
    IsOpen (limitPoint '' s ∪ range (leaf : Index.{u} → Base.{u})) := by
  rw [base_open]
  refine ⟨?_, fun n => ?_⟩
  · convert hs using 1
    ext k
    simp
  · by_cases hn : (n : Seq.{u}) ∈ s
    · convert isOpen_univ (X := Seq.{u}) using 1
      ext k
      induction k using OnePoint.rec <;> simp [hn]
    · convert (OnePoint.isOpen_range_coe (X := Index.{u})) using 1
      ext k
      induction k using OnePoint.rec <;> simp [hn, OnePoint.coe_ne_infty]

theorem connected_map_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {g : X → Base.{u}} (hg : Continuous g) (x y : X) : g x = g y := by
  by_cases h : ∃ n, leaf n ∈ range g
  · obtain ⟨n, hn⟩ := h
    have hsub := (isPreconnected_range hg).subset_isClopen (leaf_clopen n) ⟨leaf n, hn, rfl⟩
    exact (hsub (mem_range_self x)).trans (hsub (mem_range_self y)).symm
  · let r : Base.{u} → Seq.{u}
      | .limitPoint k => k
      | .leaf _ => OnePoint.infty
    have hleft (z : X) : limitPoint (r (g z)) = g z := by
      generalize hz : g z = a
      cases a with
      | limitPoint k => rfl
      | leaf n => exact (h ⟨n, z, hz⟩).elim
    have hcont : Continuous (r ∘ g) := by
      rw [continuous_def]
      intro s hs
      convert (extended_open hs).preimage hg using 1
      ext z
      change r (g z) ∈ s ↔ g z ∈ limitPoint '' s ∪ range leaf
      nth_rw 2 [← hleft z]
      simp
    exact (hleft x).symm.trans ((congrArg limitPoint
      ((isPreconnected_range hcont).subsingleton (mem_range_self x) (mem_range_self y))).trans
      (hleft y))

def inclusion : Seq.{u} → Base.{u} := OnePoint.rec (limitPoint OnePoint.infty) leaf

theorem coe_tendsto : Tendsto (OnePoint.some : Index.{u} → Seq.{u}) cofinite (𝓝 OnePoint.infty) := by
  rw [← cocompact_eq_cofinite, ← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

theorem inclusion_continuous : Continuous (inclusion : Seq.{u} → Base.{u}) := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
  refine ⟨?_, continuous_of_discreteTopology⟩
  change Tendsto leaf cofinite (𝓝 (limitPoint OnePoint.infty))
  rw [tendsto_nhds]
  intro s hs ha
  have hl := limitPoint_continuous.continuousAt.tendsto.comp coe_tendsto
  have hEventually : ∀ᶠ n : Index.{u} in cofinite, limitPoint (n : Seq.{u}) ∈ s :=
    (tendsto_nhds.mp hl) s hs ha
  obtain ⟨n, hn⟩ := hEventually.exists
  have hb := (branch_continuous n).continuousAt.tendsto.comp coe_tendsto
  exact (tendsto_nhds.mp hb) s hs hn

theorem compact_tests {X : Type u} [TopologicalSpace X] {s : Set X} :
    IsOpen[TopologicalSpace.compactlyGenerated.{u} X] s ↔
      ∀ (T : CompHaus.{u}) (g : C(T, X)), IsOpen (g ⁻¹' s) := by
  unfold TopologicalSpace.compactlyGenerated
  rw [isOpen_coinduced, isOpen_sigma_iff]
  constructor
  · intro h T g
    exact h ⟨T, g⟩
  · rintro h ⟨T, g⟩
    exact h T g

theorem coinduced_compactlyGenerated {X Y : Type u} [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] (q : X → Y) :
    @UCompactlyGeneratedSpace.{u, u} Y (TopologicalSpace.coinduced q inferInstance) := by
  let : TopologicalSpace Y := TopologicalSpace.coinduced q inferInstance
  constructor
  intro s hs
  change IsOpen (q ⁻¹' s)
  apply UCompactlyGeneratedSpace.le_compactlyGenerated (X := X)
  apply compact_tests.mpr
  intro T g
  exact compact_tests.mp hs T ((⟨q, continuous_coinduced_rng⟩ : C(X, Y)).comp g)

instance baseCompactlyGenerated : UCompactlyGeneratedSpace.{u} Base.{u} :=
  coinduced_compactlyGenerated quotientMap

abbrev A := CompactlyGenerated.of.{u} Base.{u}
abbrev CSpace := CompactlyGenerated.of.{u} Seq.{u}
abbrev Q := CompactlyGenerated.of.{u} Source.{u}

def f : CSpace.{u} ⟶ A.{u} :=
  CompactlyGenerated.ofHom ⟨inclusion, inclusion_continuous⟩

def q : Q.{u} ⟶ A.{u} :=
  CompactlyGenerated.ofHom ⟨quotientMap, quotient_isQuotient.continuous⟩

theorem fibration : S_mo_82507.IsSerreFibration (f : CSpace.{u} ⟶ A.{u}) := by
  intro n
  constructor
  intro a b sq
  let retract : ULift.{u} ((Fin n → unitInterval) × unitInterval) →
      ULift.{u} (Fin n → unitInterval) := fun z => ⟨z.down.1⟩
  have hretract : Continuous retract :=
    continuous_uliftUp.comp (continuous_fst.comp continuous_uliftDown)
  let lift : (TopCat.uliftFunctor.{u, 0}).obj (TopCat.of ((Fin n → unitInterval) × unitInterval)) ⟶
      CSpace.{u}.toTop :=
    TopCat.ofHom ⟨fun z => a (retract z), a.hom.continuous.comp hretract⟩
  refine ⟨⟨⟨lift, ?_, ?_⟩⟩⟩
  · apply ConcreteCategory.hom_ext
    intro x
    rfl
  · apply ConcreteCategory.hom_ext
    intro z
    have h := congrArg (fun m => m (retract z)) sq.w
    change inclusion (a (retract z)) = b (ULift.up (z.down.1, 0)) at h
    change inclusion (a (retract z)) = b z
    have hcont : Continuous (fun t : unitInterval => b (ULift.up (z.down.1, t))) :=
      b.hom.continuous.comp (continuous_uliftUp.comp (continuous_const.prodMk continuous_id))
    exact h.trans (connected_map_constant hcont 0 z.down.2)

abbrev Slice := Over A.{u}
abbrev X : Slice.{u} := Over.mk q
abbrev Y : Slice.{u} := Over.mk (𝟙 A.{u})
abbrev p : Slice.{u} := Over.mk f

def quotientArrow : X.{u} ⟶ Y.{u} := Over.homMk q (Category.comp_id _)

def inclusionArrow : p.{u} ⟶ Y.{u} := Over.homMk f (Category.comp_id _)

def sectionMap : Base.{u} → Source.{u}
  | .limitPoint k => Sum.inl k
  | .leaf n => Sum.inr (⟨0⟩, (n : Seq.{u}))

theorem section_spec (a : Base.{u}) : quotientMap (sectionMap a) = a := by
  cases a <;> rfl

theorem over_ext {s t : Slice.{u}} {a b : s ⟶ t}
    (h : ∀ x : s.left, a.left x = b.left x) : a = b :=
  Over.OverMorphism.ext (ConcreteCategory.hom_ext _ _ h)

structure DiscreteCopy (T : Type u) where
  val : T

instance (T : Type u) : TopologicalSpace (DiscreteCopy T) := ⊥

instance (T : Type u) : DiscreteTopology (DiscreteCopy T) := ⟨rfl⟩

abbrev Relation := DiscreteCopy { xy : Source.{u} × Source.{u} //
  quotientMap xy.1 = quotientMap xy.2 }

def relationLeft (r : Relation.{u}) : Source.{u} := r.val.1.1

def relationRight (r : Relation.{u}) : Source.{u} := r.val.1.2

theorem relation_eq (r : Relation.{u}) :
    quotientMap (relationLeft r) = quotientMap (relationRight r) := r.val.2

abbrev R : Slice.{u} := Over.mk
  (CompactlyGenerated.ofHom ⟨quotientMap ∘ relationLeft, continuous_of_discreteTopology⟩)

def r₁ : R.{u} ⟶ X.{u} :=
  Over.homMk (CompactlyGenerated.ofHom ⟨relationLeft, continuous_of_discreteTopology⟩) rfl

def r₂ : R.{u} ⟶ X.{u} :=
  Over.homMk (CompactlyGenerated.ofHom ⟨relationRight, continuous_of_discreteTopology⟩)
    (ConcreteCategory.hom_ext _ _ fun r => (relation_eq r).symm)

theorem coequalizes : r₁.{u} ≫ quotientArrow = r₂ ≫ quotientArrow :=
  over_ext relation_eq

def descFun (s : Cofork r₁.{u} r₂.{u}) (b : Base.{u}) : s.pt.left :=
  s.π.left (sectionMap b)

theorem descFun_spec (s : Cofork r₁.{u} r₂.{u}) (x : Source.{u}) :
    descFun s (quotientMap x) = s.π.left x := by
  let r : Relation.{u} := ⟨⟨(sectionMap (quotientMap x), x), section_spec _⟩⟩
  exact congrArg (fun m : R.{u} ⟶ s.pt => m.left r) s.condition

def quotientDesc (s : Cofork r₁.{u} r₂.{u}) : Y.{u} ⟶ s.pt := by
  have hc : Continuous (descFun s) := by
    apply quotient_isQuotient.continuous_iff.mpr
    have he : descFun s ∘ quotientMap = fun x : Source.{u} => s.π.left x :=
      funext (descFun_spec s)
    rw [he]
    exact (ConcreteCategory.hom s.π.left).continuous
  refine Over.homMk (CompactlyGenerated.ofHom ⟨descFun s, hc⟩) ?_
  apply ConcreteCategory.hom_ext
  intro b
  have h := congrArg (fun (m : Q.{u} ⟶ A.{u}) => m (sectionMap b)) (Over.w s.π)
  exact h.trans (section_spec b)

def quotientColimit : IsColimit (Cofork.ofπ quotientArrow.{u} coequalizes) := by
  refine Cofork.IsColimit.mk _ quotientDesc (fun s => over_ext (descFun_spec s)) ?_
  intro s m hm
  apply over_ext
  intro b
  have e := congrArg (fun k : X.{u} ⟶ s.pt => k.left (sectionMap b)) hm
  change m.left (quotientMap (sectionMap b)) = s.π.left (sectionMap b) at e
  rw [section_spec] at e
  exact e

def sourceMark : Source.{u} → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem sourceMark_continuous : Continuous (sourceMark : Source.{u} → ℕ) :=
  continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩

def seqMark : Seq.{u} → ℕ := OnePoint.rec 0 (fun _ => 1)

@[simp] theorem seqMark_infty : seqMark (OnePoint.infty : Seq.{u}) = 0 := rfl

@[simp] theorem seqMark_coe (n : Index.{u}) : seqMark (n : Seq.{u}) = 1 := rfl

@[simp] theorem inclusion_infty :
    inclusion (OnePoint.infty : Seq.{u}) = limitPoint OnePoint.infty := rfl

@[simp] theorem inclusion_coe (n : Index.{u}) : inclusion (n : Seq.{u}) = leaf n := rfl

theorem mark_spec (x : Source.{u}) (z : Seq.{u}) (h : quotientMap x = inclusion z) :
    sourceMark x = seqMark z := by
  cases x with
  | inl k =>
    induction z using OnePoint.rec with
    | infty => rfl
    | coe n => simp [quotientMap] at h
  | inr nk =>
    obtain ⟨m, k⟩ := nk
    induction z using OnePoint.rec with
    | infty =>
      induction k using OnePoint.rec with
      | infty => simp [quotientMap, OnePoint.coe_ne_infty] at h
      | coe i => simp [quotientMap] at h
    | coe n => rfl

theorem seqMark_not_continuous : ¬ Continuous (seqMark : Seq.{u} → ℕ) := by
  intro h
  have ht := h.continuousAt.tendsto.comp coe_tendsto
  have he : ∀ᶠ n : Index.{u} in cofinite, seqMark (n : Seq.{u}) ∈ ({0} : Set ℕ) :=
    tendsto_nhds.mp ht _ (isOpen_discrete _) (by simp)
  obtain ⟨n, hn⟩ := he.exists
  simp at hn

abbrev LabelSpace := Base.{u} ⊕ Base.{u}
abbrev W : Slice.{u} := Over.mk (CompactlyGenerated.ofHom
  (⟨Sum.elim id id, continuous_sum_dom.mpr ⟨continuous_id, continuous_id⟩⟩ :
    C(LabelSpace.{u}, Base.{u})))

def label (n : ℕ) (b : Base.{u}) : LabelSpace.{u} :=
  if n = 0 then Sum.inl b else Sum.inr b

theorem label_continuous : Continuous (Function.uncurry (label : ℕ → Base.{u} → LabelSpace.{u})) := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  by_cases hn : n = 0
  · simpa [Function.uncurry, label, hn] using
      (continuous_inl : Continuous (Sum.inl : Base.{u} → LabelSpace.{u}))
  · simpa [Function.uncurry, label, hn] using
      (continuous_inr : Continuous (Sum.inr : Base.{u} → LabelSpace.{u}))

def readLabel : LabelSpace.{u} → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem read_continuous : Continuous (readLabel : LabelSpace.{u} → ℕ) :=
  continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩

theorem read_label (x : Source.{u}) (b : Base.{u}) :
    readLabel (label (sourceMark x) b) = sourceMark x := by
  cases x <;> simp [label, readLabel, sourceMark]

abbrev Z : Slice.{u} :=
  Over.mk (CompactlyGenerated.ofHom
    ⟨fun z : DiscreteCopy Seq.{u} => inclusion z.val, continuous_of_discreteTopology⟩)

def toX : Z.{u} ⟶ X.{u} :=
  Over.homMk (CompactlyGenerated.ofHom
    ⟨fun z : DiscreteCopy Seq.{u} => sectionMap (inclusion z.val), continuous_of_discreteTopology⟩)
    (ConcreteCategory.hom_ext _ _ fun z => section_spec (inclusion z.val))

def toP : Z.{u} ⟶ p.{u} :=
  Over.homMk (CompactlyGenerated.ofHom
    ⟨fun z : DiscreteCopy Seq.{u} => z.val, continuous_of_discreteTopology⟩) rfl

theorem toX_toY : toX.{u} ≫ quotientArrow = toP ≫ inclusionArrow :=
  over_ext (fun z => section_spec (inclusion z.val))

theorem not_exponentiable : ¬ S_mo_82507.IsExponentiableInSlice (p : Slice.{u}) := by
  rintro ⟨P, fst, snd, hlim, hleft⟩
  let hs (V : Slice.{u}) := (hlim V).some
  have fst_nat {V U : Slice.{u}} (a : V ⟶ U) :
      P.map a ≫ fst.app U = fst.app V ≫ a := fst.naturality a
  have snd_nat {V U : Slice.{u}} (a : V ⟶ U) :
      P.map a ≫ snd.app U = snd.app V :=
    (snd.naturality a).trans (Category.comp_id _)
  let h : P.obj X ⟶ W := Over.homMk (CompactlyGenerated.ofHom
    ⟨fun z => label (sourceMark ((fst.app X).left z)) ((P.obj X).hom z),
      label_continuous.comp (((sourceMark_continuous.comp
        (ConcreteCategory.hom (fst.app X).left).continuous)).prodMk
        (ConcreteCategory.hom (P.obj X).hom).continuous)⟩)
    (ConcreteCategory.hom_ext _ _ fun z => by
      change Sum.elim id id (label (sourceMark ((fst.app X).left z)) ((P.obj X).hom z)) =
        (P.obj X).hom z
      unfold label
      split <;> rfl)
  have mark_at (z : (P.obj X).left) :
      sourceMark ((fst.app X).left z) = seqMark ((snd.app X).left z) := by
    apply mark_spec
    exact (congrArg (fun m => m z) (Over.w (fst.app X))).trans
      (congrArg (fun m => m z) (Over.w (snd.app X))).symm
  have map_h (a : R ⟶ X) (z : (P.obj R).left) :
      (P.map a ≫ h).left z =
        label (seqMark ((snd.app R).left z)) ((P.obj R).hom z) := by
    change label (sourceMark ((fst.app X).left ((P.map a).left z)))
      ((P.obj X).hom ((P.map a).left z)) = _
    rw [mark_at]
    have hn : (snd.app X).left ((P.map a).left z) = (snd.app R).left z :=
      congrArg (fun m => m.left z) (snd_nat a)
    have hw : (P.obj X).hom ((P.map a).left z) = (P.obj R).hom z :=
      congrArg (fun m => m z) (Over.w (P.map a))
    rw [hn, hw]
  have hEq : P.map r₁ ≫ h = P.map r₂ ≫ h :=
    over_ext (fun z => (map_h r₁ z).trans (map_h r₂ z).symm)
  let : P.IsLeftAdjoint := hleft
  let hc := (isColimitMapCoconeCoforkEquiv P coequalizes)
    (isColimitOfPreserves P quotientColimit)
  let m : P.obj Y ⟶ W := hc.desc (Cofork.ofπ h hEq)
  have hm : P.map quotientArrow ≫ m = h :=
    hc.fac (Cofork.ofπ h hEq) WalkingParallelPair.one
  let s : p ⟶ P.obj Y := BinaryFan.IsLimit.lift (hs Y) inclusionArrow (𝟙 p)
  let t : Z ⟶ P.obj X := BinaryFan.IsLimit.lift (hs X) toX toP
  have sf : s ≫ fst.app Y = inclusionArrow := BinaryFan.IsLimit.lift_fst (hs Y) _ _
  have ss : s ≫ snd.app Y = 𝟙 p := BinaryFan.IsLimit.lift_snd (hs Y) _ _
  have tf : t ≫ fst.app X = toX := BinaryFan.IsLimit.lift_fst (hs X) _ _
  have ts : t ≫ snd.app X = toP := BinaryFan.IsLimit.lift_snd (hs X) _ _
  have move : t ≫ P.map quotientArrow = toP ≫ s := by
    apply BinaryFan.IsLimit.hom_ext (hs Y)
    · change (t ≫ P.map quotientArrow) ≫ fst.app Y = (toP ≫ s) ≫ fst.app Y
      rw [Category.assoc, fst_nat, ← Category.assoc, tf, Category.assoc, sf, toX_toY]
    · change (t ≫ P.map quotientArrow) ≫ snd.app Y = (toP ≫ s) ≫ snd.app Y
      rw [Category.assoc, snd_nat, ts, Category.assoc, ss, Category.comp_id]
  have eqLabel : toP ≫ s ≫ m = t ≫ h := by
    rw [← Category.assoc, ← move, Category.assoc, hm]
  apply seqMark_not_continuous
  let mark : Seq.{u} → ℕ := fun c => readLabel (m.left (s.left c))
  have mark_cont : Continuous mark :=
    read_continuous.comp ((ConcreteCategory.hom m.left).continuous.comp
      (ConcreteCategory.hom s.left).continuous)
  convert mark_cont using 1
  funext c
  have e := congrArg (fun k : Z ⟶ W => readLabel (k.left ⟨c⟩)) eqLabel
  change mark c = readLabel (label (sourceMark ((fst.app X).left (t.left ⟨c⟩)))
    ((P.obj X).hom (t.left ⟨c⟩))) at e
  rw [read_label, mark_at] at e
  have et : (snd.app X).left (t.left ⟨c⟩) = c :=
    congrArg (fun k : Z ⟶ p => k.left ⟨c⟩) ts
  rw [et] at e
  exact e.symm

end OMA.Mo82507

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82507.main) := by
  intro h
  exact OMA.Mo82507.not_exponentiable
    (h OMA.Mo82507.A OMA.Mo82507.CSpace OMA.Mo82507.f OMA.Mo82507.fibration)
