import OMAStatements.S_mo_216314
import Mathlib

namespace OMA.S_mo_216314

open Set TopologicalSpace Topology Function Cardinal Order

universe u v

private abbrev CountableOrdinals := ↥(Iio (Ordinal.omega (1 : Ordinal.{u})))

private theorem countableOrdinals_not_isDSpace : ¬ IsDSpace CountableOrdinals.{u} := by
  let X := CountableOrdinals.{u}
  intro hD
  let N (x : X) : Opens X :=
    ⟨Subtype.val ⁻¹' Iio (succ x.val), isOpen_Iio.preimage continuous_subtype_val⟩
  obtain ⟨D, hClosed, hDiscrete, hCover⟩ :=
    hD N (fun x => lt_succ x.val)
  have hUnbounded (x : X) : ∃ d ∈ D, x < d := by
    let next : X := ⟨succ x.val, (isSuccLimit_omega 1).succ_lt x.property⟩
    obtain ⟨d, hd, hnext⟩ := hCover next
    change succ x.val < succ d.val at hnext
    have hle : succ x.val ≤ d.val := lt_succ_iff.mp hnext
    exact ⟨d, hd, (lt_succ x.val).trans_le hle⟩
  have hInfinite : D.Infinite := by
    letI : Nonempty X := ⟨⟨0, Ordinal.omega_pos 1⟩⟩
    intro hFinite
    obtain ⟨b, hb⟩ := hFinite.bddAbove
    obtain ⟨d, hd, hbd⟩ := hUnbounded b
    exact (not_lt_of_ge (hb hd)) hbd
  let seq := hInfinite.natEmbedding D
  let f (n : ℕ) : X := (seq n).val
  have hf : Injective f := Subtype.val_injective.comp seq.injective
  let b : Ordinal.{u} := ⨆ n, (f n).val
  have hCard (n : ℕ) : (f n).val.card ≤ ℵ₀ :=
    lt_aleph_one_iff.mp (lt_omega_iff_card_lt.mp (f n).property)
  have hbCard : b.card ≤ ℵ₀ :=
    Ordinal.card_iSup_le_lift (by simp) hCard
  have hb : b < Ordinal.omega 1 :=
    lt_omega_iff_card_lt.mpr (lt_aleph_one_iff.mpr hbCard)
  let bound : X := ⟨b, hb⟩
  have hImage : Subtype.val '' Iic bound = Icc (⊥ : Ordinal.{u}) b := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨bot_le, hx⟩
    · intro ha
      exact ⟨⟨a, ha.2.trans_lt hb⟩, ha.2, rfl⟩
  have hCompact : IsCompact (Iic bound) :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (by rw [hImage]; exact isCompact_Icc)
  have hFinite : (Iic bound ∩ D).Finite :=
    (hCompact.inter_right hClosed).finite (hDiscrete.mono inter_subset_right)
  have hRange : range f ⊆ Iic bound ∩ D := by
    rintro _ ⟨n, rfl⟩
    exact ⟨Ordinal.le_iSup (fun n => (f n).val) n, (seq n).property⟩
  exact infinite_range_of_injective hf (hFinite.subset hRange)

private theorem isDSpace_of_retraction {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : C(X, Y)) (r : Y → X)
    (hr : Continuous r) (hLeft : LeftInverse r e)
    (hClosed : ∀ (D : Set Y), IsClosed D → ∀ y ∈ D, e (r y) ∈ D)
    (hY : IsDSpace Y) : IsDSpace X := by
  intro N hN
  let N' (y : Y) : Opens Y := ⟨r ⁻¹' (N (r y) : Set X), (N (r y)).isOpen.preimage hr⟩
  obtain ⟨D, hDc, hDd, hCover⟩ := hY N' (fun y => hN (r y))
  refine ⟨e ⁻¹' D, hDc.preimage e.continuous,
    hDd.preimage e.continuous.continuousOn hLeft.injective, ?_⟩
  intro x
  obtain ⟨d, hd, hx⟩ := hCover (e x)
  change r (e x) ∈ N (r d) at hx
  exact ⟨r d, hClosed D hDc d hd, hLeft x ▸ hx⟩

private theorem isDSpace_sierpinski : IsDSpace Prop := by
  classical
  intro N hN
  have hAll : (N False : Set Prop) = Set.univ := by
    have h := (N False).isOpen.mem_nhds (hN False)
    rw [nhds_false] at h
    exact Filter.mem_top.mp h
  have hClosed : IsClosed ({False} : Set Prop) := by
    refine isOpen_compl_iff.mp ?_
    have heq : ({False} : Set Prop)ᶜ = {True} := by
      ext p
      simp
    rw [heq]
    exact isOpen_singleton_true
  refine ⟨{False}, hClosed, subsingleton_singleton.isDiscrete, ?_⟩
  intro p
  refine ⟨False, mem_singleton _, ?_⟩
  change p ∈ (N False : Set Prop)
  rw [hAll]
  exact mem_univ p

private theorem sierpinski_factorization_isDSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] (e : C(X, Y))
    (hY : IsDSpace Y)
    (hFactor : ∀ f : C(X, Prop), ∃! g : C(Y, Prop), g.comp e = f) : IsDSpace X := by
  classical
  have hOpenSurj (U : Set X) (hU : IsOpen U) :
      ∃ V : Set Y, IsOpen V ∧ e ⁻¹' V = U := by
    let f : C(X, Prop) := ⟨(· ∈ U), isOpen_iff_continuous_mem.mp hU⟩
    obtain ⟨g, hg, _⟩ := hFactor f
    refine ⟨{y | g y}, continuous_Prop.mp g.continuous, Set.ext fun x => ?_⟩
    exact Iff.of_eq (congrArg (fun k : C(X, Prop) => k x) hg)
  have hOpenInj (V W : Set Y) (hV : IsOpen V) (hW : IsOpen W)
      (hEq : e ⁻¹' V = e ⁻¹' W) : V = W := by
    let g : C(Y, Prop) := ⟨(· ∈ V), isOpen_iff_continuous_mem.mp hV⟩
    let g' : C(Y, Prop) := ⟨(· ∈ W), isOpen_iff_continuous_mem.mp hW⟩
    obtain ⟨k, _, hUnique⟩ := hFactor (g.comp e)
    have hComp : g'.comp e = g.comp e := by
      apply ContinuousMap.ext
      intro x
      exact (congrArg (fun S : Set X => x ∈ S) hEq).symm
    have hEqMaps := (hUnique g rfl).trans (hUnique g' hComp).symm
    exact Set.ext fun y => Iff.of_eq (congrArg (fun k : C(Y, Prop) => k y) hEqMaps)
  have hClosedInj (V W : Set Y) (hV : IsClosed V) (hW : IsClosed W)
      (hEq : e ⁻¹' V = e ⁻¹' W) : V = W := by
    apply compl_injective
    exact hOpenInj Vᶜ Wᶜ hV.isOpen_compl hW.isOpen_compl
      (by rw [preimage_compl, preimage_compl, hEq])
  -- Pull back each singleton closure along the unit.
  have hNonempty (y : Y) : (e ⁻¹' closure ({y} : Set Y)).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hEmpty
    have hClosure := hClosedInj (closure ({y} : Set Y)) ∅ isClosed_closure isClosed_empty
      (by simpa only [preimage_empty] using hEmpty)
    have hy : y ∈ closure ({y} : Set Y) := subset_closure (mem_singleton y)
    rw [hClosure] at hy
    exact hy
  have hUnique (y : Y) : (e ⁻¹' closure ({y} : Set Y)).Subsingleton := by
    intro x hx x' hx'
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hx'V, hDisj⟩ := t2_separation hne
    obtain ⟨U', hU', heU⟩ := hOpenSurj U hU
    obtain ⟨V', hV', heV⟩ := hOpenSurj V hV
    have hDisj' : U' ∩ V' = ∅ := by
      apply hOpenInj _ _ (hU'.inter hV') isOpen_empty
      rw [preimage_inter, heU, heV, preimage_empty]
      exact disjoint_iff_inter_eq_empty.mp hDisj
    have hxU' : e x ∈ U' := show x ∈ e ⁻¹' U' from heU.symm ▸ hxU
    have hx'V' : e x' ∈ V' := show x' ∈ e ⁻¹' V' from heV.symm ▸ hx'V
    have hy : y ∈ U' ∩ V' :=
      ⟨(specializes_iff_mem_closure.mpr hx).mem_open hU' hxU',
        (specializes_iff_mem_closure.mpr hx').mem_open hV' hx'V'⟩
    rw [hDisj'] at hy
    exact hy
  let r (y : Y) : X := (hNonempty y).choose
  have hrMem (y : Y) : e (r y) ∈ closure ({y} : Set Y) := (hNonempty y).choose_spec
  have hLeft : LeftInverse r e := fun x =>
    hUnique (e x) (hrMem (e x)) (subset_closure (mem_singleton (e x)))
  have hInseparable (y : Y) : Inseparable (e (r y)) y := by
    apply inseparable_iff_closure_eq.mpr
    apply hClosedInj _ _ isClosed_closure isClosed_closure
    have hSub : closure ({e (r y)} : Set Y) ⊆ closure ({y} : Set Y) :=
      closure_minimal (singleton_subset_iff.mpr (hrMem y)) isClosed_closure
    refine Subset.antisymm (preimage_mono hSub) ?_
    intro x hx
    have heq := hUnique y hx (hrMem y)
    rw [heq]
    exact subset_closure (mem_singleton (e (r y)))
  have hr : Continuous r := by
    refine continuous_def.mpr fun U hU => ?_
    obtain ⟨V, hV, hEq⟩ := hOpenSurj U hU
    have hPreimage : r ⁻¹' U = V := by
      rw [← hEq]
      exact Set.ext fun y => (hInseparable y).mem_open_iff hV
    rwa [hPreimage]
  exact isDSpace_of_retraction e r hr hLeft
    (fun D hD y hy => ((hInseparable y).mem_closed_iff hD).mpr hy) hY

private theorem isDSpace_cofinite (A : Type u) : IsDSpace (CofiniteTopology A) := by
  classical
  intro N hN
  rcases isEmpty_or_nonempty (CofiniteTopology A) with h | h
  · exact ⟨∅, isClosed_empty, subsingleton_empty.isDiscrete, fun x => (h.false x).elim⟩
  obtain ⟨a⟩ := h
  let D := insert a ((N a : Set (CofiniteTopology A))ᶜ)
  have hFinite : D.Finite :=
    ((CofiniteTopology.isOpen_iff.mp (N a).isOpen) ⟨a, hN a⟩).insert a
  refine ⟨D, hFinite.isClosed, hFinite.isDiscrete, ?_⟩
  intro x
  by_cases hx : x ∈ N a
  · exact ⟨a, mem_insert _ _, hx⟩
  · exact ⟨x, mem_insert_of_mem _ hx, hN x⟩

private theorem continuous_cofinite_of_closed_fibers {X A : Type*} [TopologicalSpace X]
    {f : X → CofiniteTopology A} (hf : ∀ a, IsClosed (f ⁻¹' {a})) : Continuous f := by
  refine continuous_iff_isClosed.mpr fun S hS => ?_
  rcases CofiniteTopology.isClosed_iff.mp hS with rfl | hFinite
  · simpa only [preimage_univ] using (isClosed_univ : IsClosed (Set.univ : Set X))
  · rw [← biUnion_preimage_singleton]
    exact hFinite.isClosed_biUnion fun a _ => hf a

private theorem continuous_cofinite_of_injective {X A : Type*} [TopologicalSpace X]
    [T1Space X] {f : X → CofiniteTopology A} (hf : Injective f) : Continuous f :=
  continuous_cofinite_of_closed_fibers fun a => ((finite_singleton a).preimage hf.injOn).isClosed

private theorem cofinite_factorization_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] (e : C(X, Y))
    (hFactor : ∀ f : C(X, CofiniteTopology (ULift.{u} (Option Y))),
      ∃! g : C(Y, CofiniteTopology (ULift.{u} (Option Y))), g.comp e = f) :
    Surjective e := by
  classical
  intro y
  by_contra hMiss
  let Z := CofiniteTopology (ULift.{u} (Option Y))
  let incl (d : Y) : Z := CofiniteTopology.of (ULift.up (some d))
  let fresh : Z := CofiniteTopology.of (ULift.up none)
  have hInj : Injective incl := fun _ _ h =>
    Option.some.inj (congrArg ULift.down (CofiniteTopology.of.injective h))
  have hFresh (d : Y) : incl d ≠ fresh := fun h =>
    Option.some_ne_none _ (congrArg ULift.down (CofiniteTopology.of.injective h))
  let swap := Equiv.swap (incl y) fresh
  let g : C(Y, Z) := ⟨incl, continuous_cofinite_of_injective hInj⟩
  let g' : C(Y, Z) := ⟨swap ∘ incl, continuous_cofinite_of_injective (swap.injective.comp hInj)⟩
  have hComp : g'.comp e = g.comp e := by
    apply ContinuousMap.ext
    intro x
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hMiss ⟨x, hInj h⟩) (hFresh (e x))
  obtain ⟨k, _, hUnique⟩ := hFactor (g.comp e)
  have hEq := (hUnique g rfl).trans (hUnique g' hComp).symm
  have hy := congrArg (fun f : C(Y, Z) => f y) hEq
  change incl y = Equiv.swap (incl y) fresh (incl y) at hy
  exact hFresh y (hy.trans (Equiv.swap_apply_left _ _))

private theorem cofinite_factorization_lifts_closed {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] (e : C(X, Y))
    (hFactor : ∀ f : C(X, CofiniteTopology (Option (ULift.{v} X))),
      ∃ g : C(Y, CofiniteTopology (Option (ULift.{v} X))), g.comp e = f)
    (S : Set X) (hS : IsClosed S) : ∃ D : Set Y, IsClosed D ∧ e ⁻¹' D = S := by
  classical
  let Z := CofiniteTopology (Option (ULift.{v} X))
  let f (x : X) : Z := CofiniteTopology.of (if x ∈ S then none else some (ULift.up x))
  have hFiber : f ⁻¹' {CofiniteTopology.of none} = S := by
    ext x
    change CofiniteTopology.of (if x ∈ S then none else some (ULift.up x)) =
      CofiniteTopology.of none ↔ x ∈ S
    by_cases hx : x ∈ S <;> simp [hx]
  have hf : Continuous f := by
    apply continuous_cofinite_of_closed_fibers
    intro z
    obtain ⟨a, rfl⟩ := CofiniteTopology.of.surjective z
    cases a with
    | none => rwa [hFiber]
    | some a =>
      have hSub : f ⁻¹' {CofiniteTopology.of (some a)} ⊆ {a.down} := by
        intro x hx
        have heq : (if x ∈ S then none else some (ULift.up x)) = some a :=
          CofiniteTopology.of.injective hx
        split at heq
        · contradiction
        · exact congrArg ULift.down (Option.some.inj heq)
      exact ((finite_singleton _).subset hSub).isClosed
  obtain ⟨g, hg⟩ := hFactor ⟨f, hf⟩
  refine ⟨g ⁻¹' {CofiniteTopology.of none}, isClosed_singleton.preimage g.continuous, ?_⟩
  change ((g.comp e : C(X, Z)) : X → Z) ⁻¹' {CofiniteTopology.of none} = S
  rw [hg]
  exact hFiber

private theorem cofinite_factorization_isDSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y]
    (e : C(X, Y)) (hY : IsDSpace Y)
    (hFactor : ∀ (Z : Type (max u v)) (tZ : TopologicalSpace Z),
      letI := tZ
      T1Space Z → IsDSpace Z → ∀ f : C(X, Z), ∃! g : C(Y, Z), g.comp e = f) : IsDSpace X := by
  have hSurj : Surjective e := cofinite_factorization_surjective e
    (hFactor _ inferInstance inferInstance (isDSpace_cofinite _))
  have hLift (S : Set X) (hS : IsClosed S) : ∃ D : Set Y, IsClosed D ∧ e ⁻¹' D = S :=
    cofinite_factorization_lifts_closed e
      (fun f => (hFactor _ inferInstance inferInstance (isDSpace_cofinite _) f).exists) S hS
  have hInj : Injective e := by
    intro x x' h
    obtain ⟨D, _, hD⟩ := hLift {x} isClosed_singleton
    have hx : x ∈ e ⁻¹' D := hD.symm ▸ mem_singleton x
    have hx' : x' ∈ e ⁻¹' D := show e x' ∈ D by rw [← h]; exact hx
    rw [hD] at hx'
    exact (mem_singleton_iff.mp hx').symm
  let eqv := Equiv.ofBijective e ⟨hInj, hSurj⟩
  let r : Y → X := eqv.symm
  have hr : Continuous r := by
    refine continuous_iff_isClosed.mpr fun S hS => ?_
    obtain ⟨D, hD, hPreimage⟩ := hLift S hS
    have hEq : r ⁻¹' S = D := by
      rw [← hPreimage]
      ext y
      change e (r y) ∈ D ↔ y ∈ D
      rw [show e (r y) = y from eqv.apply_symm_apply y]
    rwa [hEq]
  exact isDSpace_of_retraction e r hr eqv.symm_apply_apply
    (fun D _ y hy => show e (r y) ∈ D by
      rw [show e (r y) = y from eqv.apply_symm_apply y]
      exact hy) hY

end OMA.S_mo_216314

theorem OMA.solution : type_of% @OMA.S_mo_216314.main := by
  open OMA.S_mo_216314 in
  constructor
  · rintro ⟨Y, tY, e, hY, hFactor⟩
    exact countableOrdinals_not_isDSpace
      (@sierpinski_factorization_isDSpace _ Y _ _ tY e hY
        (hFactor Prop inferInstance isDSpace_sierpinski))
  · rintro ⟨Y, tY, e, hT1, hY, hFactor⟩
    exact countableOrdinals_not_isDSpace
      (@cofinite_factorization_isDSpace _ Y _ _ tY hT1 e hY hFactor)
