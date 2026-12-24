import Mathlib

/-!
# Higher K-theory groups and Fredholm operators

Source: https://mathoverflow.net/questions/337506/higher-k-theory-groups-and-fredholm-operators

For a compact Hausdorff space X, the question asks for a Fredholm-operator
presentation of complex K¹(X), taking the Atiyah–Jänich theorem in degree zero
as given.

Use Atiyah's circle-kernel definition of K¹(X) (Characters and cohomology of
finite groups, §2, https://webhomes.maths.ed.ac.uk/~v1ranick/papers/atiyahch.pdf).
It consists of the virtual complex bundles on X × S¹ whose restriction to
X × {1} is zero. The corresponding operator presentation consists of homotopy
classes of norm-continuous circle families of Fredholm operators parametrized
by X, whose evaluation at 1 is homotopic to the constant identity family.
Equivalently, these are classes of maps X → C(S¹, Fred(H)), with the
compact-open topology on the loop space, satisfying that evaluation condition.

Here H is the standard infinite-dimensional separable complex Hilbert space
ℓ²(ℕ, ℂ). The equivalence sends a loop family to the Atiyah–Jänich index of
the uncurried family on X × S¹. We use the natural, identity-normalized index
bijection granted by the question. The bundle model for K⁰ follows mo-182420.
-/

namespace OMA.S_mo_337506

noncomputable section

open Bundle

universe u v

noncomputable abbrev HilbertSpace := lp (fun _ : ℕ => ℂ) 2

abbrev Fredholm :=
  {T : HilbertSpace →L[ℂ] HilbertSpace //
    IsClosed (Set.range T) ∧ FiniteDimensional ℂ T.toLinearMap.ker ∧
      FiniteDimensional ℂ (HilbertSpace ⧸ T.toLinearMap.range)}

noncomputable def identityOperator : Fredholm := by
  refine ⟨ContinuousLinearMap.id ℂ HilbertSpace, ?_, ?_, ?_⟩
  · change IsClosed (Set.range (id : HilbertSpace → HilbertSpace))
    rw [Set.range_id]
    exact isClosed_univ
  · change FiniteDimensional ℂ (LinearMap.id : HilbertSpace →ₗ[ℂ] HilbertSpace).ker
    rw [LinearMap.ker_id]
    infer_instance
  · change FiniteDimensional ℂ
      (HilbertSpace ⧸ (LinearMap.id : HilbertSpace →ₗ[ℂ] HilbertSpace).range)
    rw [LinearMap.range_id]
    infer_instance

abbrev BundleModel := Fin 0 → ℂ

structure BundleFamily (X : Type u) where
  Fiber : X → Type
  [fiberGroup : ∀ x, AddCommGroup (Fiber x)]
  [fiberModule : ∀ x, Module ℂ (Fiber x)]
  topology : TopologicalSpace (TotalSpace BundleModel Fiber)

instance {X : Type u} (E : BundleFamily X) (x : X) : AddCommGroup (E.Fiber x) :=
  E.fiberGroup x

instance {X : Type u} (E : BundleFamily X) (x : X) : Module ℂ (E.Fiber x) :=
  E.fiberModule x

instance {X : Type u} (E : BundleFamily X) : TopologicalSpace (TotalSpace BundleModel E.Fiber) :=
  E.topology

def BundleFamily.IsVectorBundle {X : Type u} [TopologicalSpace X] (E : BundleFamily X) :
    Prop :=
  ∀ x : X, ∃ (n : ℕ)
    (e : Trivialization (Fin n → ℂ) (TotalSpace.proj (F := BundleModel) (E := E.Fiber))),
    x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, ∃ l : E.Fiber y ≃ₗ[ℂ] (Fin n → ℂ),
        ∀ w, (e (TotalSpace.mk' BundleModel y w)).2 = l w

def BundleFamily.Isomorphic {X : Type u} (E F : BundleFamily X) : Prop :=
  ∃ e : ∀ x, E.Fiber x ≃ₗ[ℂ] F.Fiber x,
    IsHomeomorph (fun z : TotalSpace BundleModel E.Fiber => TotalSpace.mk' BundleModel z.proj (e z.proj z.snd))

def BundleFamily.sum {X : Type u} (E F : BundleFamily X) : BundleFamily X where
  Fiber x := E.Fiber x × F.Fiber x
  fiberGroup _ := inferInstance
  fiberModule _ := inferInstance
  topology := TopologicalSpace.induced
    (fun z : TotalSpace BundleModel (fun x => E.Fiber x × F.Fiber x) =>
      (TotalSpace.mk' BundleModel z.proj z.snd.1, TotalSpace.mk' BundleModel z.proj z.snd.2))
    inferInstance

def BundleFamily.pullback {X : Type u} {Y : Type v} [TopologicalSpace X]
    (f : X → Y) (E : BundleFamily Y) : BundleFamily X where
  Fiber x := E.Fiber (f x)
  fiberGroup x := E.fiberGroup (f x)
  fiberModule x := E.fiberModule (f x)
  topology := pullbackTopology BundleModel E.Fiber f

abbrev ComplexBundle (X : Type u) [TopologicalSpace X] :=
  {E : BundleFamily X // E.IsVectorBundle}

abbrev BundlePair (X : Type u) [TopologicalSpace X] :=
  ComplexBundle X × ComplexBundle X

def SameVirtualBundle {X : Type u} [TopologicalSpace X] (P Q : BundlePair X) : Prop :=
  ∃ G : ComplexBundle X,
    ((P.1.val.sum Q.2.val).sum G.val).Isomorphic ((Q.1.val.sum P.2.val).sum G.val)

abbrev KGroup (X : Type u) [TopologicalSpace X] :=
  Quot (@SameVirtualBundle X _)

private def trivialZeroFamily (X : Type u) [TopologicalSpace X] : BundleFamily X where
  Fiber := Bundle.Trivial X BundleModel
  fiberGroup _ := inferInstanceAs (AddCommGroup BundleModel)
  fiberModule _ := inferInstanceAs (Module ℂ BundleModel)
  topology := Bundle.Trivial.topologicalSpace X BundleModel

private def trivialZeroBundle (X : Type u) [TopologicalSpace X] : ComplexBundle X :=
  ⟨trivialZeroFamily X, by
    intro x
    refine ⟨0, Bundle.Trivial.trivialization X BundleModel, Set.mem_univ _, ?_⟩
    intro y _
    exact ⟨LinearEquiv.refl ℂ BundleModel, fun _ => rfl⟩⟩

/-- The zero virtual bundle, represented by the rank-zero trivial bundle minus itself. -/
def zeroClass (X : Type u) [TopologicalSpace X] : KGroup X :=
  Quot.mk SameVirtualBundle (trivialZeroBundle X, trivialZeroBundle X)

/-- The graph of pullback on virtual bundles. -/
def PullsBack {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (b : KGroup Y) (a : KGroup X) : Prop :=
  ∃ (P : BundlePair Y) (Q : BundlePair X),
    Quot.mk SameVirtualBundle P = b ∧ Quot.mk SameVirtualBundle Q = a ∧
      ((P.1.val.pullback f).Isomorphic Q.1.val) ∧
      ((P.2.val.pullback f).Isomorphic Q.2.val)

abbrev HomotopyClasses (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] :=
  Quot (@ContinuousMap.Homotopic X Y _ _)

def homotopyClass {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : HomotopyClasses X Y :=
  Quot.mk ContinuousMap.Homotopic f

def precompose {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) : HomotopyClasses Y Z → HomotopyClasses X Z :=
  Quot.lift (fun g => homotopyClass (g.comp f))
    (fun _ _ h => Quot.sound (h.comp (ContinuousMap.Homotopic.refl f)))

def postcompose {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) : HomotopyClasses X Y → HomotopyClasses X Z :=
  Quot.lift (fun g => homotopyClass (f.comp g))
    (fun _ _ h => Quot.sound ((ContinuousMap.Homotopic.refl f).comp h))

/-- The natural degree-zero index bijection used in the question. -/
structure AtiyahJanich where
  index (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    HomotopyClasses X Fredholm ≃ KGroup X
  index_pullback {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
      (f : C(X, Y)) (b : HomotopyClasses Y Fredholm) (a : KGroup X) :
    PullsBack f (index Y b) a ↔ index X (precompose f b) = a
  index_identity (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    index X (homotopyClass (ContinuousMap.const X identityOperator)) = zeroClass X

def circleSlice (X : Type u) [TopologicalSpace X] : C(X, X × Circle) :=
  (ContinuousMap.id X).prodMk (ContinuousMap.const X 1)

def KOne (X : Type u) [TopologicalSpace X] :=
  {b : KGroup (X × Circle) // PullsBack (circleSlice X) b (zeroClass X)}

abbrev FredholmLoops := C(Circle, Fredholm)

def evaluateLoop : C(FredholmLoops, Fredholm) :=
  ⟨fun loop => loop 1, continuous_eval_const (1 : Circle)⟩

def FredholmLoopClasses (X : Type u) [TopologicalSpace X] :=
  {b : HomotopyClasses X FredholmLoops //
    postcompose evaluateLoop b =
      homotopyClass (ContinuousMap.const X identityOperator)}

theorem main :
    ∀ (aj : AtiyahJanich.{u}) (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∃ e : FredholmLoopClasses X ≃ KOne X,
      ∀ (f : C(X, FredholmLoops))
        (hf : (evaluateLoop.comp f).Homotopic
          (ContinuousMap.const X identityOperator)),
        (e ⟨homotopyClass f, Quot.sound hf⟩).val =
          aj.index (X × Circle) (homotopyClass f.uncurry) := by
  sorry

end

end OMA.S_mo_337506
