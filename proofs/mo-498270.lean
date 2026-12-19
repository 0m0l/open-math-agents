import OMAStatements.S_mo_498270

/-
Crux. For all universes v and w, every type Y : Type v with a topology, and
all y : Y, let G be the constant local system with fiber ULift.{w} ℤ and
identity transport. Then there exists a class c : RelativeCohomology G
(ContinuousMap.id Y) (∅ : Set Y) 0 such that c ≠ 0.
-/

open CategoryTheory OMA.S_mo_498270

universe u v w

private noncomputable def constantIntegers (Y : Type v) [TopologicalSpace Y] : LocalSystem.{v,w} Y :=
  (Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ))

private theorem exists_nonzero_degree_zero_class {Y : Type v} [TopologicalSpace Y] (y : Y) :
    ∃ c : RelativeCohomology (constantIntegers.{v,w} Y) (ContinuousMap.id Y) ∅ 0, c ≠ 0 := by
  let G := constantIntegers.{v,w} Y
  let cochain : Cochains G (ContinuousMap.id Y) 0 := fun _ => ULift.up 1
  have hc : cochain ∈ relativeCocycles G (ContinuousMap.id Y) ∅ 0 := by
    constructor
    · intro s hs
      exact (hs ⟨firstVertex 0, rfl⟩).elim
    · funext s
      change (∑ k : Fin 2, (-1 : ℤ) ^ (k : ℕ) • (ULift.up (1 : ℤ) : ULift.{w} ℤ)) = 0
      simp [Fin.sum_univ_two]
  let cocycle : relativeCocycles G (ContinuousMap.id Y) ∅ 0 := ⟨cochain, hc⟩
  refine ⟨QuotientAddGroup.mk cocycle, ?_⟩
  intro h
  have hz := (QuotientAddGroup.eq_zero_iff _).mp h
  change cochain ∈ (⊥ : AddSubgroup (Cochains G (ContinuousMap.id Y) 0)) at hz
  have he := congrFun (AddSubgroup.mem_bot.mp hz) (ContinuousMap.const (Simplex 0) y)
  exact one_ne_zero (congrArg ULift.down he)

private noncomputable def emptySubcomplex (X : Type u) [TopologicalSpace X]
    [Topology.CWComplex (Set.univ : Set X)] : Topology.CWComplex.Subcomplex (Set.univ : Set X) where
  carrier := ∅
  I := fun _ => ∅
  closed' := isClosed_empty
  union' := by simp

private theorem not_injective_empty_source {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty X] (y : Y) (f : C(X, Y))
    (hf : Set.MapsTo f ∅ ∅) :
    ¬ Function.Injective (cohomologyPullback (constantIntegers.{v,w} Y)
      (ContinuousMap.id Y) f hf 0) := by
  intro hinj
  letI : IsEmpty (C(Simplex 0, X)) := ⟨fun s => isEmptyElim (s (firstVertex 0))⟩
  letI : Subsingleton (RelativeCohomology (constantIntegers.{v,w} Y)
      ((ContinuousMap.id Y).comp f) ∅ 0) := by
    constructor
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext s
    exact isEmptyElim s
  obtain ⟨c, hc⟩ := exists_nonzero_degree_zero_class.{v,w} y
  exact hc (hinj (Subsingleton.elim _ _))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498270.main) := by
  intro h
  have h0 := (h (X := PEmpty) (Y := PUnit) (emptySubcomplex _) (emptySubcomplex _)
    (ContinuousMap.const _ PUnit.unit) (fun x _ => PEmpty.elim x) 0
    (fun a => PEmpty.elim a.val) (fun a => PEmpty.elim a.val) (constantIntegers _)).1 0 Nat.zero_lt_one
  exact not_injective_empty_source PUnit.unit _ _ h0.1

