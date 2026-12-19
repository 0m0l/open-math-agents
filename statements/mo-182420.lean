import Mathlib

/-!
# The space of Fredholm operators as a classifying space

Source: https://mathoverflow.net/questions/182420
Asked by: user58951

Does the norm-topologized space of Fredholm operators represent complex K-theory
on paracompact Hausdorff spaces, when K is the Grothendieck group of vector
bundles? The author specifies this definition in comment 457533.

The question invokes the Atiyah–Jänich theorem in Atiyah's K-Theory. We use
the operator norm and complex scalars as in the appendix to that book.
The Hilbert space is the standard separable infinite-dimensional model
ℓ²(ℕ, ℂ). Infinite dimension is implicit in the comparison with the compact
theorem, whose point case requires operators of every integer index.
Paracompact spaces are taken to be Hausdorff, as is standard for the
paracompact extension of the compact Hausdorff setting in the question.
Vector bundles have locally constant finite rank, following Atiyah's
definition of Vect(X) cited by the asker. The rank can vary over the base.

Classifying is understood naturally under pullback. Equivalently, a single
universal virtual bundle induces a bijection on unbased homotopy classes
for each base. The virtual bundle is represented by a pair of actual bundles.

Controls: for one and two discrete points, enumerated bundle pairs with each
fiber rank between 0 and 3. Across 256 and 65536 comparisons, respectively,
the stable-sum relation agreed with equality of pointwise rank differences.

Not stated here: the further question about arbitrary base spaces, and the
follow-up in comment 457905 about the stackified definition of K-theory.
The statement concerns the paracompact case with the author's Grothendieck
group convention.
-/

namespace OMA.S_mo_182420

open Bundle

universe u v

noncomputable abbrev HilbertSpace := lp (fun _ : ℕ => ℂ) 2

def Fredholm :=
  {T : HilbertSpace →L[ℂ] HilbertSpace //
    IsClosed (Set.range T) ∧ FiniteDimensional ℂ T.toLinearMap.ker ∧
      FiniteDimensional ℂ (HilbertSpace ⧸ T.toLinearMap.range)}

noncomputable instance : TopologicalSpace Fredholm :=
  TopologicalSpace.induced Subtype.val inferInstance

structure BundleFamily (X : Type u) where
  Fiber : X → Type
  [fiberGroup : ∀ x, AddCommGroup (Fiber x)]
  [fiberModule : ∀ x, Module ℂ (Fiber x)]
  topology : TopologicalSpace (TotalSpace Unit Fiber)

instance {X : Type u} (E : BundleFamily X) (x : X) : AddCommGroup (E.Fiber x) :=
  E.fiberGroup x

instance {X : Type u} (E : BundleFamily X) (x : X) : Module ℂ (E.Fiber x) :=
  E.fiberModule x

instance {X : Type u} (E : BundleFamily X) : TopologicalSpace (TotalSpace Unit E.Fiber) :=
  E.topology

def BundleFamily.IsVectorBundle {X : Type u} [TopologicalSpace X] (E : BundleFamily X) :
    Prop :=
  ∀ x : X, ∃ (n : ℕ)
    (e : Trivialization (Fin n → ℂ) (TotalSpace.proj (F := Unit) (E := E.Fiber))),
    x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, ∃ l : E.Fiber y ≃ₗ[ℂ] (Fin n → ℂ),
        ∀ w, (e (TotalSpace.mk' Unit y w)).2 = l w

def BundleFamily.Isomorphic {X : Type u} (E F : BundleFamily X) : Prop :=
  ∃ e : ∀ x, E.Fiber x ≃ₗ[ℂ] F.Fiber x,
    IsHomeomorph (fun z : TotalSpace Unit E.Fiber => TotalSpace.mk' Unit z.proj (e z.proj z.snd))

def BundleFamily.sum {X : Type u} (E F : BundleFamily X) : BundleFamily X where
  Fiber x := E.Fiber x × F.Fiber x
  fiberGroup _ := inferInstance
  fiberModule _ := inferInstance
  topology := TopologicalSpace.induced
    (fun z : TotalSpace Unit (fun x => E.Fiber x × F.Fiber x) =>
      (TotalSpace.mk' Unit z.proj z.snd.1, TotalSpace.mk' Unit z.proj z.snd.2))
    inferInstance

def BundleFamily.pullback {X : Type u} {Y : Type v} [TopologicalSpace X]
    (f : X → Y) (E : BundleFamily Y) : BundleFamily X where
  Fiber x := E.Fiber (f x)
  fiberGroup x := E.fiberGroup (f x)
  fiberModule x := E.fiberModule (f x)
  topology := pullbackTopology Unit E.Fiber f

abbrev ComplexBundle (X : Type u) [TopologicalSpace X] :=
  {E : BundleFamily X // E.IsVectorBundle}

abbrev BundlePair (X : Type u) [TopologicalSpace X] :=
  ComplexBundle X × ComplexBundle X

def SameVirtualBundle {X : Type u} [TopologicalSpace X] (P Q : BundlePair X) : Prop :=
  ∃ G : ComplexBundle X,
    ((P.1.val.sum Q.2.val).sum G.val).Isomorphic ((Q.1.val.sum P.2.val).sum G.val)

abbrev KGroup (X : Type u) [TopologicalSpace X] :=
  Quot (@SameVirtualBundle X _)

abbrev HomotopyClasses (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] :=
  Quot (@ContinuousMap.Homotopic X Y _ _)

def IsPullbackClass {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (P : BundlePair Y) (k : KGroup X) : Prop :=
  ∃ Q : BundlePair X, Quot.mk SameVirtualBundle Q = k ∧
    (P.1.val.pullback f).Isomorphic Q.1.val ∧ (P.2.val.pullback f).Isomorphic Q.2.val

theorem main :
    ∃ P : BundlePair Fredholm,
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X],
        ∃ e : HomotopyClasses X Fredholm ≃ KGroup X,
          ∀ (f : C(X, Fredholm)) (k : KGroup X),
            e (Quot.mk ContinuousMap.Homotopic f) = k ↔ IsPullbackClass f P k := by
  sorry

end OMA.S_mo_182420
