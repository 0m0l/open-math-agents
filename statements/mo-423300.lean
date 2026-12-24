import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.Logic.Small.Defs
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Non-equivalent spaces with the same homotopy groups

Source: https://mathoverflow.net/questions/423300

The post asks two questions. The first is open-ended (what conditions on two spaces with
isomorphic homotopy groups ensure they are weakly homotopy equivalent). The second is a sharp
yes/no question: can there be a proper class of topological spaces (or Kan complexes) all having
the same homotopy groups (and `π₀`) that are pairwise not weakly homotopy equivalent?

We formalize the negative answer to this second question for both topological spaces and Kan
complexes: for any fixed set `C : Type u` of path/connected components and any fixed family of
groups `G : C → ℕ → Type u` prescribing `π_{n+1}` on each component, and for any universe `v`,
the quotient of all topological spaces in `TopCat.{v}` (respectively, all Kan complexes in
`SSet.{v}`) realizing `(C, G)` by zigzag weak homotopy equivalence is `u`-small (a set, not a
proper class).

For Kan complexes, Mathlib does not yet bundle the group multiplication on simplicial homotopy
groups, so we define `KanPi n X x` as the type of relative homotopy classes of pointed
`(n + 1)`-simplices `(Δ[n + 1], ∂Δ[n + 1]) ⟶ (X, x)` and require bijections
`KanPi n X x ≃ G (e (SSet.π₀.mk x)) n`. Since every group isomorphism forgets to a bijection,
smallness of this larger collection immediately implies smallness for Kan complexes with
isomorphic homotopy groups.
-/

open CategoryTheory Simplicial
open scoped Topology

namespace OMA.S_mo_423300

universe u v

/-- The map on path components `ZerothHomotopy` induced by a continuous map in `TopCat`. -/
def mapZerothHomotopy {X Y : TopCat.{v}} (f : X ⟶ Y) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f.hom x))
    (fun _ _ p => ZerothHomotopy.sound (p.map f.hom.continuous))

/-- Post-composition of a generalized loop by a continuous map in `TopCat`. -/
def genLoopMap {X Y : TopCat.{v}} (f : X ⟶ Y) (x : X) (n : ℕ)
    (p : GenLoop (Fin (n + 1)) X x) : GenLoop (Fin (n + 1)) Y (f.hom x) :=
  ⟨f.hom.comp p.1, fun y hy => congrArg f.hom (p.2 y hy)⟩

/-- The map on `π_{n+1}` induced by a continuous map in `TopCat`. -/
noncomputable def mapHomotopyGroup {X Y : TopCat.{v}} (f : X ⟶ Y) (x : X) (n : ℕ) :
    HomotopyGroup.Pi (n + 1) X x → HomotopyGroup.Pi (n + 1) Y (f.hom x) :=
  Quotient.lift (fun p => Quotient.mk _ (genLoopMap f x n p))
    (fun _ _ h => Quotient.sound (Nonempty.map (fun H => H.compContinuousMap f.hom) h))

/-- A continuous map is a weak homotopy equivalence if it induces bijections on `π₀` and on
`π_{n+1}` at every basepoint. -/
def IsTopWeakEquiv {X Y : TopCat.{v}} (f : X ⟶ Y) : Prop :=
  Function.Bijective (mapZerothHomotopy f) ∧
    ∀ (x : X) (n : ℕ), Function.Bijective (mapHomotopyGroup f x n)

/-- Two topological spaces are weakly homotopy equivalent if they are connected by a finite
zigzag of weak homotopy equivalences. -/
def TopWeaklyEquiv (X Y : TopCat.{v}) : Prop :=
  Relation.EqvGen (fun A B : TopCat.{v} => ∃ f : A ⟶ B, IsTopWeakEquiv f) X Y

/-- A topological space has prescribed path components `C` and homotopy groups `G`. -/
def HasTopHomotopyGroups (X : TopCat.{v}) (C : Type u) (G : C → ℕ → Type u)
    [∀ c n, Group (G c n)] : Prop :=
  ∃ e : ZerothHomotopy X ≃ C,
    ∀ (x : X) (n : ℕ),
      Nonempty (HomotopyGroup.Pi (n + 1) X x ≃* G (e (ZerothHomotopy.mk x)) n)

/-- The type of topological spaces in `TopCat.{v}` with prescribed homotopy groups `(C, G)`. -/
def TopSpaceWithHG (C : Type u) (G : C → ℕ → Type u) [∀ c n, Group (G c n)] :
    Type (v + 1) :=
  { X : TopCat.{v} // HasTopHomotopyGroups X C G }

/-- Weak homotopy equivalence as a `Setoid` on topological spaces realizing `(C, G)`. -/
def topWeakEquivSetoid (C : Type u) (G : C → ℕ → Type u) [∀ c n, Group (G c n)] :
    Setoid (TopSpaceWithHG.{u, v} C G) :=
  Setoid.comap Subtype.val ⟨TopWeaklyEquiv, Relation.EqvGen.is_equivalence _⟩

/-- The `(n + 1)`-st simplicial homotopy set of a simplicial set `X` at a vertex `x`: relative
homotopy classes of pointed `(n + 1)`-simplices `(Δ[n + 1], ∂Δ[n + 1]) ⟶ (X, x)`. -/
def KanPi (n : ℕ) (X : SSet.{v}) (x : X _⦋0⦌) : Type v :=
  SSet.RelativeMorphism.HomotopyClass (SSet.boundary (n + 1))
    (SSet.Subcomplex.ofSimplex x)
    (SSet.const ⟨x, SSet.Subcomplex.mem_ofSimplex_obj x⟩)

/-- The map on `KanPi n` induced by a morphism of simplicial sets. -/
def mapKanPi {X Y : SSet.{v}} (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ) :
    KanPi n X x → KanPi n Y (f.app _ x) :=
  fun h =>
    h.postcomp (SSet.RelativeMorphism.ofSimplex₀ f x (f.app _ x) rfl)
      (SSet.comp_const _ _)

/-- A morphism of simplicial sets is a weak homotopy equivalence if it induces bijections on
`π₀` and on `KanPi n` at every vertex. -/
def IsKanWeakEquiv {X Y : SSet.{v}} (f : X ⟶ Y) : Prop :=
  Function.Bijective (SSet.mapπ₀ f) ∧
    ∀ (x : X _⦋0⦌) (n : ℕ), Function.Bijective (mapKanPi f x n)

/-- Two Kan complexes are weakly homotopy equivalent if they are connected by a finite zigzag
of weak homotopy equivalences between Kan complexes. -/
def KanWeaklyEquiv (X Y : SSet.{v}) : Prop :=
  Relation.EqvGen
    (fun A B : SSet.{v} =>
      SSet.KanComplex A ∧ SSet.KanComplex B ∧ ∃ f : A ⟶ B, IsKanWeakEquiv f)
    X Y

/-- A simplicial set is a Kan complex with prescribed connected components `C` and simplicial
homotopy sets `G`. -/
def HasKanHomotopyGroups (X : SSet.{v}) (C : Type u) (G : C → ℕ → Type u)
    [∀ c n, Group (G c n)] : Prop :=
  SSet.KanComplex X ∧
    ∃ e : SSet.π₀ X ≃ C,
      ∀ (x : X _⦋0⦌) (n : ℕ),
        Nonempty (KanPi n X x ≃ G (e (SSet.π₀.mk x)) n)

/-- The type of Kan complexes in `SSet.{v}` realizing `(C, G)`. -/
def KanComplexWithHG (C : Type u) (G : C → ℕ → Type u) [∀ c n, Group (G c n)] :
    Type (v + 1) :=
  { X : SSet.{v} // HasKanHomotopyGroups X C G }

/-- Weak homotopy equivalence as a `Setoid` on Kan complexes realizing `(C, G)`. -/
def kanWeakEquivSetoid (C : Type u) (G : C → ℕ → Type u) [∀ c n, Group (G c n)] :
    Setoid (KanComplexWithHG.{u, v} C G) :=
  Setoid.comap Subtype.val ⟨KanWeaklyEquiv, Relation.EqvGen.is_equivalence _⟩

/-- There is no proper class of pairwise non-weakly-equivalent topological spaces, nor of Kan
complexes, realizing a fixed set `C` of path/connected components and fixed homotopy groups
`G` on each component: in any universe `v`, the quotient by weak homotopy equivalence is
`u`-small. -/
theorem main :
    ∀ (C : Type u) (G : C → ℕ → Type u) [∀ c n, Group (G c n)],
      Small.{u} (Quotient (topWeakEquivSetoid.{u, v} C G)) ∧
      Small.{u} (Quotient (kanWeakEquivSetoid.{u, v} C G)) := by
  sorry

end OMA.S_mo_423300
