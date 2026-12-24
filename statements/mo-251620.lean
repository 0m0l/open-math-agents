/-
MathOverflow 251620: Model structure on spaces with local coefficients
Source: https://mathoverflow.net/questions/251620

Asks whether there exists a model structure on the category of topological spaces
equipped with a local system (a functor from the fundamental groupoid to abelian
groups, where a morphism (X, F) -> (Y, G) is a continuous map phi : X -> Y together
with a natural transformation F => phi* G) whose weak equivalences are the
isomorphisms in singular homology with local coefficients.
-/
import Mathlib

open CategoryTheory
open scoped Classical

namespace OMA.S_mo_251620

noncomputable section

/-- A topological space equipped with a local system of abelian groups. -/
structure TopLocSys where
  space : TopCat.{0}
  sys : FundamentalGroupoid space ⥤ AddCommGrpCat.{0}

/-- A morphism `(X, F) → (Y, G)` is a continuous map `φ : X → Y` together with a
natural transformation `F ⟶ φ* G`. -/
structure TopLocSys.Hom (X Y : TopLocSys) where
  map : X.space ⟶ Y.space
  nat : X.sys ⟶ FundamentalGroupoid.map map.hom ⋙ Y.sys

/-- Identity morphism in `TopLocSys`. -/
def TopLocSys.Hom.id (X : TopLocSys) : TopLocSys.Hom X X where
  map := 𝟙 X.space
  nat :=
    { app := fun x => 𝟙 (X.sys.obj x)
      naturality := fun x y p =>
        (Category.comp_id _).trans
          ((Category.id_comp _).symm.trans
            (congrArg (𝟙 _ ≫ ·)
              (congrArg X.sys.map
                (Quotient.inductionOn
                  (motive := fun q : Path.Homotopic.Quotient x.as y.as =>
                    q.map (ContinuousMap.id X.space) = q)
                  p fun _ => congrArg Quotient.mk'' (Path.ext (funext fun _ => rfl))).symm))) }

/-- Composition of morphisms in `TopLocSys`. -/
def TopLocSys.Hom.comp {X Y Z : TopLocSys}
    (f : TopLocSys.Hom X Y) (g : TopLocSys.Hom Y Z) : TopLocSys.Hom X Z where
  map := f.map ≫ g.map
  nat :=
    { app := fun x => f.nat.app x ≫ g.nat.app ⟨f.map x.as⟩
      naturality := fun x y p =>
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ g.nat.app _) (f.nat.naturality p)).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (f.nat.app _ ≫ ·) (g.nat.naturality (p.map f.map.hom))).trans
                ((Category.assoc _ _ _).symm.trans
                  (congrArg ((f.nat.app _ ≫ g.nat.app _) ≫ ·)
                    (congrArg Z.sys.map
                      (Quotient.inductionOn
                        (motive := fun q : Path.Homotopic.Quotient x.as y.as =>
                          (q.map f.map.hom).map g.map.hom = q.map (g.map.hom.comp f.map.hom))
                        p fun _ => congrArg Quotient.mk'' (Path.ext (funext fun _ => rfl))))))))) }

instance : Category TopLocSys where
  Hom := TopLocSys.Hom
  id := TopLocSys.Hom.id
  comp := TopLocSys.Hom.comp
  id_comp f :=
    congrArg (TopLocSys.Hom.mk f.map)
      (NatTrans.ext (funext fun x => Category.id_comp (f.nat.app x)))
  comp_id f :=
    congrArg (TopLocSys.Hom.mk f.map)
      (NatTrans.ext (funext fun x => Category.comp_id (f.nat.app x)))
  assoc f g h :=
    congrArg (TopLocSys.Hom.mk (f.map ≫ g.map ≫ h.map))
      (NatTrans.ext (funext fun x =>
        Category.assoc (f.nat.app x) (g.nat.app ⟨f.map x.as⟩) (h.nat.app ⟨g.map (f.map x.as)⟩)))

/-- The `i`-th face map `Δⁿ → Δⁿ⁺¹` on standard topological simplices. -/
def faceMap (n : ℕ) (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

/-- The canonical straight-line path from vertex `0` to vertex `1` in `Δⁿ⁺¹`. -/
def edge01StdPath (n : ℕ) :
    Path (stdSimplex.vertex (0 : Fin (n + 2)) : stdSimplex ℝ (Fin (n + 2)))
      (stdSimplex.vertex (1 : Fin (n + 2))) where
  toFun t :=
    stdSimplex.map (fun i : Fin 2 => if i = 0 then (0 : Fin (n + 2)) else 1)
      (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun :=
    (stdSimplex.continuous_map _).comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' :=
    (congrArg (stdSimplex.map (fun i : Fin 2 => if i = 0 then (0 : Fin (n + 2)) else 1))
      (stdSimplexHomeomorphUnitInterval.symm_apply_apply (stdSimplex.vertex 0))).trans
      (stdSimplex.map_vertex _ 0)
  target' :=
    (congrArg (stdSimplex.map (fun i : Fin 2 => if i = 0 then (0 : Fin (n + 2)) else 1))
      (stdSimplexHomeomorphUnitInterval.symm_apply_apply (stdSimplex.vertex 1))).trans
      (stdSimplex.map_vertex _ 1)

/-- Singular `n`-chains on `X` with coefficients in the local system `X.sys`,
with each singular simplex `σ : Δⁿ → X` carrying a coefficient in `X.sys(σ(v₀))`. -/
abbrev localChain (X : TopLocSys) (n : ℕ) : Type :=
  Π₀ (σ : C(stdSimplex ℝ (Fin (n + 1)), X.space)),
    (X.sys.obj ⟨σ (stdSimplex.vertex 0)⟩ : Type)

/-- The singular boundary map `∂ₙ : Cₙ₊₁(X; F) → Cₙ(X; F)` with local coefficients:
for `a ∈ F(σ(v₀))`, the `0`-th face transports `a` along the `0-1` edge of `σ`, while
faces `j + 1` preserve the base vertex `v₀` and carry sign `(-1)^(j + 1)`. -/
def localBoundary (X : TopLocSys) (n : ℕ) :
    localChain X (n + 1) →+ localChain X n :=
  DFinsupp.liftAddHom fun σ =>
    let face0 : X.sys.obj ⟨σ (stdSimplex.vertex 0)⟩ →+ localChain X n :=
      (DFinsupp.singleAddHom
        (fun τ : C(stdSimplex ℝ (Fin (n + 1)), X.space) =>
          (X.sys.obj ⟨τ (stdSimplex.vertex 0)⟩ : Type))
        (σ.comp (faceMap n 0))).comp
        (X.sys.map
          (FundamentalGroupoid.fromPath (Quotient.mk'' ((edge01StdPath n).map σ.continuous)) ≫
            eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
              ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
                (congrArg stdSimplex.vertex
                  ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm))).hom
    let faceSucc (j : Fin (n + 1)) : X.sys.obj ⟨σ (stdSimplex.vertex 0)⟩ →+ localChain X n :=
      ((-1 : ℤ) ^ (j.val + 1)) •
        ((DFinsupp.singleAddHom
          (fun τ : C(stdSimplex ℝ (Fin (n + 1)), X.space) =>
            (X.sys.obj ⟨τ (stdSimplex.vertex 0)⟩ : Type))
          (σ.comp (faceMap n j.succ))).comp
          (X.sys.map
            (eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
              ((stdSimplex.map_vertex j.succ.succAbove 0).trans
                (congrArg stdSimplex.vertex
                  (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)))).symm))).hom)
    face0 + ∑ j : Fin (n + 1), faceSucc j

/-- The subgroup of singular `n`-cycles with local coefficients. -/
def localCycles (X : TopLocSys) : (n : ℕ) → AddSubgroup (localChain X n)
  | 0 => ⊤
  | n + 1 => (localBoundary X n).ker

/-- The subgroup of singular `n`-boundaries with local coefficients. -/
def localBoundaries (X : TopLocSys) (n : ℕ) : AddSubgroup (localChain X n) :=
  (localBoundary X n).range

/-- The chain map `Cₙ(X; F) → Cₙ(Y; G)` induced by a morphism `f : (X, F) → (Y, G)`. -/
def localChainMap {X Y : TopLocSys} (f : X ⟶ Y) (n : ℕ) :
    localChain X n →+ localChain Y n :=
  DFinsupp.liftAddHom fun σ =>
    (DFinsupp.singleAddHom
      (fun τ : C(stdSimplex ℝ (Fin (n + 1)), Y.space) =>
        (Y.sys.obj ⟨τ (stdSimplex.vertex 0)⟩ : Type))
      (f.map.hom.comp σ)).comp
      (f.nat.app ⟨σ (stdSimplex.vertex 0)⟩).hom

/-- A morphism in `TopLocSys` is a local homology equivalence if it induces an isomorphism
(bijection) on singular homology `Zₙ / Bₙ` with local coefficients in every degree `n`. -/
def IsLocalHomologyEquiv {X Y : TopLocSys} (f : X ⟶ Y) : Prop :=
  ∀ n : ℕ,
    (∀ y ∈ localCycles Y n,
      ∃ x ∈ localCycles X n, localChainMap f n x - y ∈ localBoundaries Y n) ∧
    (∀ x ∈ localCycles X n,
      localChainMap f n x ∈ localBoundaries Y n → x ∈ localBoundaries X n)

/-- The morphism property of local homology equivalences in `TopLocSys`. -/
def localHomologyEquiv : MorphismProperty TopLocSys :=
  fun _ _ f => IsLocalHomologyEquiv f

/-- Does there exist a model structure on `TopLocSys` whose weak equivalences are
precisely the isomorphisms in singular homology with local coefficients? -/
theorem main :
    ∃ (M : HomotopicalAlgebra.ModelCategory TopLocSys),
      @HomotopicalAlgebra.weakEquivalences TopLocSys _ M.categoryWithWeakEquivalences =
        localHomologyEquiv := by
  sorry

end

end OMA.S_mo_251620
