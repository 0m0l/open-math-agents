import OMAStatements.S_mo_429513

namespace OMA.P_mo_429513

open ContinuousMap Set OMA.S_mo_429513
open scoped unitInterval

universe u

variable {A B D X Y : Type u}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
variable [TopologicalSpace X] [TopologicalSpace Y]

private theorem homotopic_eq_discrete [DiscreteTopology D] {f g : C(A, D)}
    (h : f.Homotopic g) : f = g := by
  obtain ⟨H⟩ := h
  ext a
  have he := TotallyDisconnectedSpace.eq_of_continuous
    (fun t : I => H (t, a)) (H.continuous.comp (continuous_id.prodMk continuous_const)) 0 1
  rwa [H.apply_zero, H.apply_one] at he

private theorem dominated_transport (e : HomotopyEquiv X Y)
    (h : DominatedBy A X) : DominatedBy A Y := by
  obtain ⟨f, g, h⟩ := h
  refine ⟨f.comp e.invFun, e.toFun.comp g, ?_⟩
  have he := (Homotopic.refl f).comp (e.left_inv.comp (Homotopic.refl g))
  exact he.trans h

private theorem dominated_of_product (h : ProductSplit A X) : DominatedBy A X := by
  obtain ⟨B, ⟨b⟩, ⟨e⟩⟩ := h
  apply dominated_transport e.symm
  exact ⟨ContinuousMap.fst, (ContinuousMap.id A).prodMk (ContinuousMap.const A b),
    Homotopic.refl _⟩

private theorem dominated_of_wedge (h : WedgeSplit A X) : DominatedBy A X := by
  obtain ⟨B, a, b, ⟨e⟩⟩ := h
  apply dominated_transport e.symm
  have hglue : ∀ s t, wedgeRel a b s t →
      Sum.elim id (fun _ : B => a) s = Sum.elim id (fun _ : B => a) t := by
    rintro _ _ ⟨rfl, rfl⟩
    rfl
  let f : C(Wedge a b, A) :=
    ⟨Quot.lift (Sum.elim id (fun _ : B => a)) hglue,
      continuous_quot_lift hglue (continuous_sumElim.mpr ⟨continuous_id, continuous_const⟩)⟩
  let g : C(A, Wedge a b) :=
    ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩
  exact ⟨f, g, Homotopic.refl _⟩

private def wedgePUnitSum (a : A) :
    Wedge a (Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ B) ≃ₜ A ⊕ B := by
  let fold : A ⊕ (PUnit.{u + 1} ⊕ B) → A ⊕ B :=
    Sum.elim Sum.inl (Sum.elim (fun _ => Sum.inl a) Sum.inr)
  have hglue : ∀ s t, wedgeRel a (Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ B) s t →
      fold s = fold t := by
    rintro _ _ ⟨rfl, rfl⟩
    rfl
  let unfoldMap : A ⊕ B → Wedge a (Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ B) :=
    Sum.elim (fun x => Quot.mk _ (Sum.inl x)) (fun y => Quot.mk _ (Sum.inr (Sum.inr y)))
  refine
    { toFun := Quot.lift fold hglue
      invFun := unfoldMap
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro q
    refine Quot.inductionOn q ?_
    rintro (x | (_ | y))
    · rfl
    · exact Quot.sound ⟨rfl, rfl⟩
    · rfl
  · rintro (x | y) <;> rfl
  · exact continuous_quot_lift hglue
      (continuous_inl.sumElim (continuous_const.sumElim continuous_inr))
  · exact (continuous_quot_mk.comp continuous_inl).sumElim
      (continuous_quot_mk.comp (continuous_inr.comp continuous_inr))

private def sumRightMap (f : C(A, X)) : C(A ⊕ B, X ⊕ B) :=
  ⟨Sum.map f id, continuous_sumMap.mpr ⟨f.continuous, continuous_id⟩⟩

private theorem sumRightHomotopic {f g : C(A, X)} (h : f.Homotopic g) :
    (sumRightMap (B := B) f).Homotopic (sumRightMap g) := by
  obtain ⟨H⟩ := h
  let F : I × (A ⊕ B) → X ⊕ B := fun p =>
    Sum.elim (fun q : I × A => Sum.inl (H q)) (fun q : I × B => Sum.inr q.2)
      (Homeomorph.prodSumDistrib p)
  have hc : Continuous F :=
    ((continuous_inl.comp H.continuous).sumElim
      (continuous_inr.comp continuous_snd)).comp Homeomorph.prodSumDistrib.continuous
  refine ⟨⟨⟨F, hc⟩, ?_, ?_⟩⟩
  · rintro (a | b)
    · change Sum.inl (H (0, a)) = Sum.inl (f a)
      rw [H.apply_zero]
    · rfl
  · rintro (a | b)
    · change Sum.inl (H (1, a)) = Sum.inl (g a)
      rw [H.apply_one]
    · rfl

private def sumRightEquiv (e : HomotopyEquiv A X) :
    HomotopyEquiv (A ⊕ B) (X ⊕ B) where
  toFun := sumRightMap e.toFun
  invFun := sumRightMap e.invFun
  left_inv := by
    have hcomp : (sumRightMap (B := B) e.invFun).comp (sumRightMap e.toFun) =
        sumRightMap (e.invFun.comp e.toFun) := by ext (x | y) <;> rfl
    have hid : sumRightMap (B := B) (ContinuousMap.id A) = ContinuousMap.id (A ⊕ B) := by
      ext (x | y) <;> rfl
    rw [hcomp, ← hid]
    exact sumRightHomotopic e.left_inv
  right_inv := by
    have hcomp : (sumRightMap (B := B) e.toFun).comp (sumRightMap e.invFun) =
        sumRightMap (e.toFun.comp e.invFun) := by ext (x | y) <;> rfl
    have hid : sumRightMap (B := B) (ContinuousMap.id X) = ContinuousMap.id (X ⊕ B) := by
      ext (x | y) <;> rfl
    rw [hcomp, ← hid]
    exact sumRightHomotopic e.right_inv

private theorem dominated_discrete_wedge [DiscreteTopology D] (hD : Nonempty D)
    (h : DominatedBy A D) : WedgeSplit A D := by
  classical
  obtain ⟨f, g, h⟩ := h
  let R := Set.range g
  let S := Rᶜ
  let gr : C(A, R) :=
    ⟨fun x => ⟨g x, x, rfl⟩, g.continuous.subtype_mk _⟩
  let fr : C(R, A) := ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
  have hg : g.comp (f.comp g) = g :=
    homotopic_eq_discrete ((Homotopic.refl g).comp h)
  have hinv : gr.comp fr = ContinuousMap.id R := by
    ext x
    obtain ⟨x, a, rfl⟩ := x
    exact congrArg (fun k : C(A, D) => k a) hg
  let e : HomotopyEquiv R A :=
    ⟨fr, gr, hinv ▸ Homotopic.refl _, h⟩
  let partition : (R ⊕ S) ≃ₜ D :=
    { toEquiv := Equiv.Set.sumCompl R
      continuous_toFun := continuous_subtype_val.sumElim continuous_subtype_val
      continuous_invFun := continuous_of_discreteTopology }
  obtain ⟨d⟩ := hD
  let a := f d
  let b : PUnit.{u + 1} ⊕ S := Sum.inl PUnit.unit
  exact ⟨TopCat.of (PUnit.{u + 1} ⊕ S), a, b,
    ⟨partition.symm.toHomotopyEquiv.trans
      ((sumRightEquiv (B := S) e).trans (wedgePUnitSum a).symm.toHomotopyEquiv)⟩⟩

theorem discrete_type_splitting (hX : Nonempty X) (h : DiscreteHomotopyType X) :
    (DominatedBy A X → WedgeSplit A X) ∧
      (DominatedBy A X ↔ ProductSplit A X ∨ WedgeSplit A X) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := h
  letI : DiscreteTopology D := hD
  have forward : DominatedBy A X → WedgeSplit A X := by
    intro h
    have hne : Nonempty D := hX.map e.toFun
    obtain ⟨B, a, b, ⟨w⟩⟩ := dominated_discrete_wedge hne (dominated_transport e h)
    exact ⟨B, a, b, ⟨e.trans w⟩⟩
  exact ⟨forward, fun h => Or.inr (forward h),
    fun h => h.elim dominated_of_product dominated_of_wedge⟩

private theorem bool_excludes_preconnected {Y : TopCat.{0}} (hY : PreconnectedSpace Y) :
    ¬ Nonempty (HomotopyEquiv Bool Y) := by
  intro h
  obtain ⟨e⟩ := h
  letI : PreconnectedSpace Y := hY
  have hconst := TotallyDisconnectedSpace.eq_of_continuous e.invFun e.invFun.continuous
    (e.toFun false) (e.toFun true)
  have hinv := homotopic_eq_discrete e.left_inv
  change (e.invFun.comp e.toFun) false = (e.invFun.comp e.toFun) true at hconst
  rw [hinv] at hconst
  exact Bool.false_ne_true hconst

end OMA.P_mo_429513

theorem OMA.solution : type_of% @OMA.S_mo_429513.main := by
  open OMA.S_mo_429513 OMA.P_mo_429513 in
  refine ⟨⟨TopCat.of Bool, ?_, fun Y => bool_excludes_preconnected⟩, ?_⟩
  · intro A _
    exact (discrete_type_splitting (A := A) (X := Bool) ⟨false⟩
      ⟨TopCat.of Bool, inferInstance, ⟨ContinuousMap.HomotopyEquiv.refl Bool⟩⟩).2
  · intro X A _ _ hX h
    exact discrete_type_splitting hX h
