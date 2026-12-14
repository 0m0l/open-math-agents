import OMAStatements.S_mo_380555
import Mathlib

open CategoryTheory CategoryTheory.Limits Filter Set Topology

namespace OMA.P_mo_380555

open OMA.S_mo_380555

universe u

noncomputable section

private abbrev Base := OnePoint (ULift.{u} ℕ)

private def point (n : ℕ) : Base.{u} := OnePoint.some (ULift.up n)

private def marked (i : ℕ) (x : Base.{u}) : Bool :=
  x.elim true (fun n => decide (i ≤ n.down))

private theorem marked_continuous (i : ℕ) : Continuous (marked.{u} i) := by
  rw [OnePoint.continuous_iff_from_discrete]
  have hfinite : {n : ULift.{u} ℕ | ¬ i ≤ n.down}.Finite := by
    refine (Set.finite_range (fun j : Fin i => ULift.up j.val)).subset ?_
    intro n hn
    exact ⟨⟨n.down, Nat.lt_of_not_ge hn⟩, ULift.up_down n⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_cofinite.mpr hfinite] with n hn
  simp [marked, hn]

private theorem point_clopen (n : ℕ) : IsClopen ({point.{u} n} : Set Base.{u}) := by
  refine ⟨isClosed_singleton, ?_⟩
  simpa [point] using
    (OnePoint.isOpen_image_coe.mpr (isOpen_discrete ({ULift.up n} : Set (ULift.{u} ℕ))))

private theorem has_point {U : Set Base.{u}} (hU : IsOpen U) (h : OnePoint.infty ∈ U) :
    ∃ n, point n ∈ U := by
  have hnhds := hU.mem_nhds h
  have ht : Tendsto (OnePoint.some : ULift.{u} ℕ → Base.{u}) cofinite (𝓝 OnePoint.infty) := by
    simpa [cocompact_eq_cofinite] using
      (OnePoint.tendsto_coe_infty (X := ULift.{u} ℕ))
  obtain ⟨n, hn⟩ := (ht.eventually hnhds).exists
  exact ⟨n.down, hn⟩

private theorem fst_covering (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] : IsCoveringMap (Prod.fst : X × Y → X) := by
  intro x
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Y) ?_
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, by simp, ?_⟩
  let e : ((Prod.fst : X × Y → X) ⁻¹' (univ : Set X)) ≃ₜ X × Y :=
    (Homeomorph.setCongr (preimage_univ)).trans (Homeomorph.Set.univ _)
  let e' : X × Y ≃ₜ ↥(univ : Set X) × Y :=
    (Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Y)
  exact ⟨e.trans e', fun _ => rfl⟩

private theorem clopen_covering {X : Type*} [TopologicalSpace X] {V : Set X}
    (hV : IsClopen V) : IsCoveringMap (Subtype.val : V → X) := by
  intro x
  by_cases hx : x ∈ V
  · have h : IsEvenlyCovered (id : V → V) ⟨x, hx⟩ (PUnit.{1}) := by
      refine ⟨inferInstance, univ, mem_univ _, isOpen_univ, by simp, ?_⟩
      exact ⟨(Homeomorph.prodPUnit (univ : Set V)).symm, fun _ => rfl⟩
    exact (h.subtypeVal_comp V hV.isOpen).to_isEvenlyCovered_preimage
  · refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := PEmpty.{1}) ?_
    refine IsEvenlyCovered.of_preimage_eq_empty PEmpty (hV.isClosed.isOpen_compl.mem_nhds hx) ?_
    ext x
    simp

private def cover {X : TopCat.{u}} {Y : Type u} [TopologicalSpace Y]
    (f : C(Y, X)) (hf : IsCoveringMap f) : Cov X :=
  ⟨Over.mk (TopCat.ofHom f), hf⟩

private def subcover {X : TopCat.{u}} (V : Set X) (hV : IsClopen V) : Cov X :=
  cover ⟨Subtype.val, continuous_subtype_val⟩ (clopen_covering hV)

private def productCover (X : TopCat.{u}) (Y : Type) [TopologicalSpace Y]
    [DiscreteTopology Y] : Cov X :=
  cover ⟨Prod.fst, continuous_fst⟩ (fst_covering X Y)

private def morphism {X : TopCat.{u}} {A B : Cov X}
    (f : C(A.obj.left, B.obj.left)) (hf : ∀ a, B.obj.hom (f a) = A.obj.hom a) :
    A ⟶ B :=
  ObjectProperty.homMk (Over.homMk (TopCat.ofHom f) (TopCat.ext hf))

private abbrev eval {X : TopCat.{u}} {A B : Cov X} (f : A ⟶ B) :
    A.obj.left → B.obj.left := f.hom.left

private theorem eval_ext {X : TopCat.{u}} {A B : Cov X} {f g : A ⟶ B}
    (h : ∀ a, eval f a = eval g a) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (TopCat.ext h))

private theorem projection_eq {X : TopCat.{u}} {A B : Cov X} (f : A ⟶ B) (a : A.obj.left) :
    B.obj.hom (eval f a) = A.obj.hom a :=
  congrArg (fun h : A.obj.left ⟶ X => h a) (Over.w f.hom)

private abbrev X := TopCat.of Base.{u}

private def domainCover : Cov X.{u} := productCover X ℕ

private def targetCover : Cov X.{u} := productCover X Bool

private def alwaysTrue : domainCover.{u} ⟶ targetCover.{u} :=
  morphism ⟨fun p => (p.1, true), continuous_fst.prodMk continuous_const⟩ (fun _ => rfl)

private def withMarks : domainCover.{u} ⟶ targetCover.{u} :=
  morphism
    ⟨fun p => (p.1, marked p.2 p.1), continuous_fst.prodMk
      (continuous_prod_of_discrete_right.mpr marked_continuous)⟩ (fun _ => rfl)

private abbrev Fiber {B : TopCat.{u}} (E : Cov B) (x : B) :=
  (E.obj.hom : E.obj.left → B) ⁻¹' ({x} : Set B)

private def tail (i : ℕ) : Set Base.{u} := marked i ⁻¹' {true}

private def tailCover (i : ℕ) : Cov X.{u} :=
  subcover (tail i) ((isClopen_discrete {true}).preimage (marked_continuous i))

-- The ith sheet agrees with both maps on the clopen tail beginning at i.
private def sheet (i : ℕ) : tailCover.{u} i ⟶ domainCover.{u} :=
  morphism ⟨fun x => (x.val, i), continuous_subtype_val.prodMk continuous_const⟩ (fun _ => rfl)

private theorem sheet_condition (i : ℕ) : sheet.{u} i ≫ alwaysTrue = sheet i ≫ withMarks := by
  apply eval_ext
  intro x
  change (x.val, true) = (x.val, marked i x.val)
  exact Prod.ext rfl x.property.symm

variable [hLimits : HasFiniteLimits (Cov X.{u})]

private abbrev E := equalizer alwaysTrue.{u} withMarks.{u}

private abbrev π := equalizer.ι alwaysTrue.{u} withMarks.{u}

private theorem limit_fiber_infinite : Infinite (Fiber E.{u} OnePoint.infty) := by
  let a (i : ℕ) : (tailCover.{u} i).obj.left := ⟨OnePoint.infty, rfl⟩
  let lift (i : ℕ) := equalizer.lift (sheet.{u} i) (sheet_condition i)
  let z (i : ℕ) : Fiber E.{u} OnePoint.infty :=
    ⟨eval (lift i) (a i), projection_eq (lift i) (a i)⟩
  have hz (i : ℕ) : (eval π (z i).val).2 = i :=
    congrArg (fun k : tailCover.{u} i ⟶ domainCover.{u} => (eval k (a i)).2)
      (equalizer.lift_ι (sheet.{u} i) (sheet_condition i))
  exact Infinite.of_injective z fun i j hij =>
    (hz i).symm.trans ((congrArg (fun p : Fiber E.{u} OnePoint.infty => (eval π p.val).2) hij).trans
      (hz j))

private theorem isolated_fiber_finite (n : ℕ) : Finite (Fiber E.{u} (point n)) := by
  have hbase (z : Fiber E.{u} (point n)) : (eval π z.val).1 = point n :=
    (projection_eq π z.val).trans z.property
  have hbound (z : Fiber E.{u} (point n)) : (eval π z.val).2 < n + 1 := by
    have hz := congrArg (fun k : E.{u} ⟶ targetCover.{u} => (eval k z.val).2)
      (equalizer.condition alwaysTrue.{u} withMarks.{u})
    change true = marked (eval π z.val).2 (eval π z.val).1 at hz
    rw [hbase] at hz
    exact Nat.lt_succ_of_le (by simpa [point, marked] using hz.symm)
  let index (z : Fiber E.{u} (point n)) : Fin (n+1) := ⟨(eval π z.val).2, hbound z⟩
  apply Finite.of_injective index
  intro z w hzw
  have heq : eval π z.val = eval π w.val :=
    Prod.ext ((hbase z).trans (hbase w).symm) (congrArg Fin.val hzw)
  -- The singleton cover at the isolated point detects injectivity of the equalizer map there.
  let A := subcover (X := X.{u}) ({point.{u} n} : Set Base.{u}) (point_clopen n)
  let zmap : A ⟶ E.{u} :=
    morphism ⟨fun _ => z.val, continuous_const⟩ (fun a => z.property.trans a.property.symm)
  let wmap : A ⟶ E.{u} :=
    morphism ⟨fun _ => w.val, continuous_const⟩ (fun a => w.property.trans a.property.symm)
  have hmap : zmap ≫ π = wmap ≫ π := eval_ext (fun _ => heq)
  exact Subtype.ext (congrArg (fun k : A ⟶ E.{u} => eval k ⟨point n, rfl⟩)
    (equalizer.hom_ext hmap))

omit hLimits in
theorem no_finite_limits : ¬ HasFiniteLimits (Cov X.{u}) := by
  intro h
  let p : E.{u}.obj.left → X.{u} := E.{u}.obj.hom
  obtain ⟨hd, U, hmem, hopen, hpre, e, he⟩ := E.{u}.property OnePoint.infty
  obtain ⟨n, hn⟩ := has_point hopen hmem
  have hnear : IsEvenlyCovered p (point n) (Fiber E.{u} OnePoint.infty) :=
    ⟨hd, U, hn, hopen, hpre, e, he⟩
  have := limit_fiber_infinite.{u}
  have := isolated_fiber_finite.{u} n
  have : Finite (Fiber E.{u} OnePoint.infty) :=
    Finite.of_injective hnear.fiberHomeomorph hnear.fiberHomeomorph.injective
  exact _root_.not_finite (Fiber E.{u} OnePoint.infty)

end

end OMA.P_mo_380555

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380555.main) := by
  intro H
  obtain ⟨h, _⟩ := H (TopCat.of (OnePoint (ULift ℕ)))
  exact OMA.P_mo_380555.no_finite_limits h
