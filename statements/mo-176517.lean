import Mathlib

/-!
# Is a finite-dimensional simplicial set the homotopy colimit over a truncated simplicial category?

Source: https://mathoverflow.net/questions/176517
Asked by Alexander Körschgen.
Credit: @evnsnclr

For every simplicial set `K` that equals its `n`-skeleton, is the comparison from the
homotopy colimit of the restricted discrete diagram to `K` a weak equivalence?

The sentence specifying the full subcategory on `[0], …, [n]` gives the inclusive
cutoff and the opposite variance. The preceding sentence about the `n`-skeleton
means that all simplices above dimension `n` are degenerate.
The sentence defining `K'_m` as discrete lets us use the simplicial replacement,
which in this case is the nerve of the category of elements of the restricted
set-valued diagram. For the comparison to `K`, each vertex of a chain picks the
first vertex of its simplex and transports it back to the initial simplex of the chain.
Pulling that initial simplex back along the resulting monotone map gives a simplicial
representative of the comparison. On geometric realization it is homotopic to the
barycentric comparison by moving the selected point in each simplex from its first
vertex to its barycenter before transporting it along the chain.
Weak equivalence in the question is understood in the usual Kan–Quillen sense,
tested on path components and all positive homotopy groups of geometric realizations.

Numerical controls used the discrete two-point set at cutoff zero and the standard
1-simplex at cutoff one. For each, the comparison induced a bijection on components
computed from the vertices and edges. Enumerating all order maps between degrees
zero through two checked 62 and 1535 naturality instances, respectively.
-/

namespace OMA.S_mo_176517

open CategoryTheory Opposite

universe u

abbrev restricted (K : SSet.{u}) (n : ℕ) :=
  (SimplexCategory.Truncated.inclusion n).op ⋙ K

abbrev homotopyColimit (K : SSet.{u}) (n : ℕ) : SSet.{u} :=
  nerve (restricted K n).Elements

abbrev shape {K : SSet.{u}} {n : ℕ} (x : (restricted K n).Elements) : SimplexCategory :=
  x.1.unop.obj

def backward {K : SSet.{u}} {n : ℕ} {x y : (restricted K n).Elements}
    (f : x ⟶ y) : shape y ⟶ shape x :=
  f.val.unop.hom

def firstVertexMap {K : SSet.{u}} {n m : ℕ}
    (c : ComposableArrows (restricted K n).Elements m) :
    SimplexCategory.mk m ⟶ shape (c.obj 0) :=
  SimplexCategory.Hom.mk
    { toFun := fun j => (backward (c.map (homOfLE (Fin.zero_le j)))).toOrderHom 0
      monotone' := by
        intro i j hij
        have hc : backward (c.map (homOfLE (Fin.zero_le j))) =
            backward (c.map (homOfLE hij)) ≫
              backward (c.map (homOfLE (Fin.zero_le i))) := by
          rw [← homOfLE_comp (Fin.zero_le i) hij, c.map_comp]
          rfl
        dsimp only
        rw [hc]
        exact (backward (c.map (homOfLE (Fin.zero_le i)))).toOrderHom.monotone
          (Fin.zero_le _) }

def comparison (K : SSet.{u}) (n : ℕ) : homotopyColimit K n ⟶ K where
  app a := ↾fun c => K.map (firstVertexMap c).op (c.obj 0).2
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro c
    change ComposableArrows (restricted K n).Elements a.unop.len at c
    let g := f.unop.toOrderHom
    let d := c.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
    let e := c.map (homOfLE (Fin.zero_le (g 0)))
    change K.map (firstVertexMap d).op (d.obj 0).2 =
      K.map f (K.map (firstVertexMap c).op (c.obj 0).2)
    change K.map (firstVertexMap d).op (c.obj (g 0)).2 = _
    have hs : K.map (backward e).op (c.obj 0).2 = (c.obj (g 0)).2 := e.property
    suffices h : (backward e).op ≫ (firstVertexMap d).op = (firstVertexMap c).op ≫ f by
      rw [← hs]
      calc
        _ = K.map ((backward e).op ≫ (firstVertexMap d).op) (c.obj 0).2 :=
          (K.map_comp_apply (backward e).op (firstVertexMap d).op (c.obj 0).2).symm
        _ = K.map ((firstVertexMap c).op ≫ f) (c.obj 0).2 :=
          congrArg (fun p => K.map p (c.obj 0).2) h
        _ = _ := K.map_comp_apply (firstVertexMap c).op f (c.obj 0).2
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro j
    change (backward e).toOrderHom
        ((backward (c.map (homOfLE (g.monotone (Fin.zero_le j))))).toOrderHom 0) =
      (backward (c.map (homOfLE (Fin.zero_le (g j))))).toOrderHom 0
    rw [← homOfLE_comp (Fin.zero_le (g 0)) (g.monotone (Fin.zero_le j)), c.map_comp]
    rfl

def pathComponentsMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun {_ _} p => ZerothHomotopy.sound (p.map f.continuous))

def homotopyGroupMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (m : ℕ) (x : X) :
    HomotopyGroup.Pi m X x → HomotopyGroup.Pi m Y (f x) := by
  let postcompose (p : GenLoop (Fin m) X x) : GenLoop (Fin m) Y (f x) :=
    ⟨f.comp p.1, fun y hy => congrArg f (p.2 y hy)⟩
  exact Quotient.map postcompose (fun p q h =>
    ContinuousMap.HomotopicRel.comp_continuousMap h f)

def weakHomotopyEquivalence {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  Function.Bijective (pathComponentsMap f) ∧
    ∀ (m : ℕ) (x : X), Function.Bijective (homotopyGroupMap f (m + 1) x)

theorem main :
    ∀ (K : SSet.{u}) (n : ℕ), K.HasDimensionLE n →
      weakHomotopyEquivalence (SSet.toTop.map (comparison K n)).hom := by
  sorry

end OMA.S_mo_176517
