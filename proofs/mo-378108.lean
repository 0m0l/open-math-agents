import OMAStatements.S_mo_378108
import Mathlib

-- Problem: mo-378108
-- Upstream: https://mathoverflow.net/questions/378108
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory OMA.S_mo_378108
namespace OMA.Aux_mo_378108
universe u

theorem large (T : Type u) [Nonempty T] (X : Type (u+1)) (p : X → ZFSet.{u})
    (C : Class.{u}) (hp : ∀ x, C (p x))
    (mk : ∀ s : ZFSet.{u}, (s ≃ T) → ∃ x, p x = s) :
    (¬ ∃ S : ZFSet.{u}, ∀ s, C s ↔ s ∈ S) ∧ ¬ Small.{u} X ∧ Nonempty X := by
  let f (z : ZFSet.{u}) (i : T) := ZFSet.pair z (Ordinal.typein WellOrderingRel i).toZFSet
  let r (z : ZFSet.{u}) := ZFSet.range (f z)
  have hr (z) : ∃ x, p x = r z := by
    apply mk
    let g : T → r z := fun i => ⟨f z i, ZFSet.mem_range_self (f := f z) i⟩
    refine (Equiv.ofBijective g ⟨?_, ?_⟩).symm
    · intro i j h
      exact Ordinal.typein_injective WellOrderingRel (Ordinal.toZFSet_injective
        (ZFSet.pair_injective (show f z i = f z j from congrArg Subtype.val h)).2)
    · intro y
      obtain ⟨i, hi⟩ := ZFSet.mem_range.mp y.property
      exact ⟨i, Subtype.ext hi⟩
  choose a ha using hr
  have inj : Function.Injective r := by
    intro z w h
    obtain ⟨i⟩ := ‹Nonempty T›
    have hm : f z i ∈ r w := h ▸ (show f z i ∈ r z from ZFSet.mem_range_self (f := f z) i)
    obtain ⟨j, hj⟩ := ZFSet.mem_range.mp hm
    exact (ZFSet.pair_injective hj).1.symm
  have big : ¬ Small.{u} ZFSet.{u} := by
    intro h
    exact ZFSet.mem_irrefl (ZFSet.range id) (ZFSet.mem_range_self (f := id) (ZFSet.range id))
  refine ⟨?_, ?_, ⟨a ∅⟩⟩
  · rintro ⟨S, hS⟩
    let b : ZFSet.{u} → S := fun z => ⟨r z, (hS _).mp (ha z ▸ hp (a z))⟩
    exact big (small_of_injective (f := b) fun _ _ h => inj (congrArg Subtype.val h))
  · intro h
    exact big (small_of_injective (f := a) fun z w e =>
      inj ((ha z).symm.trans ((congrArg p e).trans (ha w))))

theorem single {X : Type (u+1)} [Groupoid.{u+1} X]
    (h : ∀ A B : X, Nonempty (A ⟶ B)) (L : X)
    (M : Type (u+1)) [Monoid M] (e : M ≃* End L) :
    Nonempty (X ≌ SingleObj M) := by
  let F := SingleObj.functor e.toMonoidHom
  have : F.Faithful := ⟨fun h => e.injective h⟩
  have : F.Full := ⟨fun f => e.surjective f⟩
  have : F.EssSurj := ⟨fun B => ⟨SingleObj.star M, ⟨(Groupoid.isoEquivHom L B).symm (h L B).some⟩⟩⟩
  have : F.IsEquivalence := ⟨by infer_instance, by infer_instance, by infer_instance⟩
  exact ⟨F.asEquivalence.symm⟩

theorem ess {X : Type (u+1)} [Groupoid.{u+1} X]
    {K : Type u} [Field K] {L : Type (u+1)} [Field L] [Algebra K L] [Small.{u} L]
    (h : Nonempty (X ≌ SingleObj (L ≃ₐ[K] L))) : EssentiallySmall.{u} X := by
  let M := L ≃ₐ[K] L
  have : Small.{u} M := small_of_injective (f := fun e : L ≃ₐ[K] L => (e : L → L))
    fun _ _ h => AlgEquiv.ext (congrFun h)
  have : LocallySmall.{u} (SingleObj M) := ⟨fun _ _ => ‹Small.{u} M›⟩
  refine (essentiallySmall_congr h.some).mpr ?_
  change EssentiallySmall.{u} (SingleObj M)
  infer_instance

theorem sepTransfer {K : Type*} [Field K] {A B : Type*} [Field A] [Field B]
    [Algebra K A] [Algebra K B] [IsSepClosure K B] (e : A ≃ₐ[K] B) :
    IsSepClosure K A := by
  refine ⟨⟨fun p hp => ?_⟩, ⟨fun x => IsSeparable.of_algHom e.toAlgHom (Algebra.IsSeparable.isSeparable K (e x))⟩⟩
  have : IsSepClosed B := IsSepClosure.sep_closed K
  have h := (IsSepClosed.splits_of_separable (p.map e.toRingEquiv.toRingHom) hp.map).map
    e.symm.toRingEquiv.toRingHom
  rw [Polynomial.map_map, show e.symm.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom =
    RingHom.id A from RingHom.ext fun x => e.symm_apply_apply x, Polynomial.map_id] at h
  exact h

theorem algTransfer {K : Type*} [Field K] {A B : Type*} [Field A] [Field B]
    [Algebra K A] [Algebra K B] [IsAlgClosure K B] (e : A ≃ₐ[K] B) :
    IsAlgClosure K A := by
  refine ⟨⟨fun p => ?_⟩, Algebra.IsAlgebraic.of_injective e.toAlgHom e.injective⟩
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed (R := K)
  have h := (IsAlgClosed.splits (p.map e.toRingEquiv.toRingHom)).map
    e.symm.toRingEquiv.toRingHom
  rw [Polynomial.map_map, show e.symm.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom =
    RingHom.id A from RingHom.ext fun x => e.symm_apply_apply x, Polynomial.map_id] at h
  exact h

end OMA.Aux_mo_378108
open OMA.Aux_mo_378108

theorem OMA.solution : type_of% @OMA.S_mo_378108.main := by
  constructor
  · intro K _
    obtain ⟨proper, big, ne⟩ := large (SeparableClosure K) (SepClosureObj K)
      (fun x => x.1.1) (sepClosureCarriers K)
      (fun x => ⟨x.1.2.1, x.1.2.2, x.2⟩) (by
        intro s e
        let : Field s := e.field
        let : Algebra K s := e.algebra K
        exact ⟨⟨⟨s, inferInstance, inferInstance⟩, sepTransfer (e.algEquiv K)⟩, rfl⟩)
    have conn (A B : SepClosureObj K) : Nonempty (A ⟶ B) := by
      let : Field A.1.1 := A.1.2.1
      let : Field B.1.1 := B.1.2.1
      let : Algebra K A.1.1 := A.1.2.2
      let : Algebra K B.1.1 := B.1.2.2
      have : IsSepClosure K A.1.1 := A.2
      have : IsSepClosure K B.1.1 := B.2
      exact ⟨IsSepClosure.equiv K A.1.1 B.1.1⟩
    have eqv (L : SepClosureObj K) :
        let : Field L.1.1 := L.1.2.1
        let : Algebra K L.1.1 := L.1.2.2
        Nonempty (SepClosureObj K ≌ SingleObj (L.1.1 ≃ₐ[K] L.1.1)) := by
      let : Field L.1.1 := L.1.2.1
      let : Algebra K L.1.1 := L.1.2.2
      exact single conn L (L.1.1 ≃ₐ[K] L.1.1)
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
    have smallCat : EssentiallySmall (SepClosureObj K) := by
      let L := ne.some
      let : Field L.1.1 := L.1.2.1
      let : Algebra K L.1.1 := L.1.2.2
      exact ess (K := K) (L := L.1.1) (eqv L)
    refine ⟨proper, big, ne, conn, smallCat, eqv, ?_⟩
    intro A B φ ψ
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    let f : A.1.1 ≃ₐ[K] B.1.1 := φ
    let g : A.1.1 ≃ₐ[K] B.1.1 := ψ
    refine ⟨f.symm.trans g, fun σ => AlgEquiv.ext fun y => ?_⟩
    change g (σ (g.symm y)) = g (f.symm (f (σ (f.symm (f (g.symm y))))))
    simp
  · intro K _
    obtain ⟨proper, big, ne⟩ := large (AlgebraicClosure K) (AlgClosureObj K)
      (fun x => x.1.1) (algClosureCarriers K)
      (fun x => ⟨x.1.2.1, x.1.2.2, x.2⟩) (by
        intro s e
        let : Field s := e.field
        let : Algebra K s := e.algebra K
        exact ⟨⟨⟨s, inferInstance, inferInstance⟩, algTransfer (e.algEquiv K)⟩, rfl⟩)
    have conn (A B : AlgClosureObj K) : Nonempty (A ⟶ B) := by
      let : Field A.1.1 := A.1.2.1
      let : Field B.1.1 := B.1.2.1
      let : Algebra K A.1.1 := A.1.2.2
      let : Algebra K B.1.1 := B.1.2.2
      have : IsAlgClosure K A.1.1 := A.2
      have : IsAlgClosure K B.1.1 := B.2
      exact ⟨IsAlgClosure.equiv K A.1.1 B.1.1⟩
    have eqv (L : AlgClosureObj K) :
        let : Field L.1.1 := L.1.2.1
        let : Algebra K L.1.1 := L.1.2.2
        Nonempty (AlgClosureObj K ≌ SingleObj (L.1.1 ≃ₐ[K] L.1.1)) := by
      let : Field L.1.1 := L.1.2.1
      let : Algebra K L.1.1 := L.1.2.2
      exact single conn L (L.1.1 ≃ₐ[K] L.1.1)
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
    have smallCat : EssentiallySmall (AlgClosureObj K) := by
      let L := ne.some
      let : Field L.1.1 := L.1.2.1
      let : Algebra K L.1.1 := L.1.2.2
      exact ess (K := K) (L := L.1.1) (eqv L)
    exact ⟨proper, big, ne, conn, smallCat, eqv⟩
