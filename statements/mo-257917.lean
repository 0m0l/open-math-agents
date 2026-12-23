import Mathlib

/-!
# Zariski vs etale torsors over abelian varieties

Source: https://mathoverflow.net/questions/257917
Credit: @qadmium
We work over ℂ, as in the question. G can be disconnected, noncommutative
or nonaffine. Algebraic groups here are separated of finite type and are
smooth in characteristic zero. For abelian varieties see Stacks, Tag 0BF9.
For a right torsor, choose a section s over the disjoint union Y of a
trivializing étale cover (Stacks, Tag 03AG). Then s(y) = s(x)c(x,y).
Conversely such cocycles glue trivial torsors as sheaves. On the pullback
to an open U along [N], writing s(x) = t(u)b(u,x) for a section t gives
exactly the equation below, which in turn makes s(x)b(u,x)⁻¹ descend.
N is positive since [N] is to be a finite étale cover. The discussion of
possible generalizations beyond abelian varieties is not an extra hypothesis.
-/

namespace OMA.S_mo_257917

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

noncomputable abbrev Base := Spec (CommRingCat.of ℂ)

noncomputable def times (A : CommGrp (Over Base)) : ℕ → (A.X ⟶ A.X)
  | 0 => SemiCartesianMonoidalCategory.toUnit A.X ≫ MonObj.one (X := A.X)
  | n + 1 => CartesianMonoidalCategory.lift (times A n) (𝟙 A.X) ≫ MonObj.mul (X := A.X)

noncomputable def product (G : Grp (Over Base)) {T : Over Base} (x y : T ⟶ G.X) :
    T ⟶ G.X :=
  CartesianMonoidalCategory.lift x y ≫ MonObj.mul (X := G.X)

variable {A : CommGrp (Over Base)} {Y : Over Base}

def Cocycle (G : Grp (Over Base)) (p : Y ⟶ A.X) (c : pullback p p ⟶ G.X) : Prop :=
  ∀ (T : Over Base) (x y z : T ⟶ Y) (h : x ≫ p = y ≫ p) (k : y ≫ p = z ≫ p),
    product G (pullback.lift x y h ≫ c) (pullback.lift y z k ≫ c) =
      pullback.lift x z (h.trans k) ≫ c

def LocallySplit (G : Grp (Over Base)) (p : Y ⟶ A.X) (c : pullback p p ⟶ G.X)
    (N : ℕ) : Prop :=
  ∀ a : A.X.left, ∃ (U : Over Base) (j : U ⟶ A.X),
    IsOpenImmersion j.left ∧ a ∈ Set.range j.left ∧
    ∃ b : pullback (j ≫ times A N) p ⟶ G.X,
      ∀ (T : Over Base) (u : T ⟶ U) (x y : T ⟶ Y)
        (h : u ≫ j ≫ times A N = x ≫ p) (k : u ≫ j ≫ times A N = y ≫ p),
        product G (pullback.lift u x h ≫ b) (pullback.lift x y (h.symm.trans k) ≫ c) =
          pullback.lift u y k ≫ b

theorem main :
    ∀ A : CommGrp (Over Base), IsProper A.X.hom → Smooth A.X.hom →
      GeometricallyConnected A.X.hom →
      ∀ G : Grp (Over Base), Smooth G.X.hom → QuasiCompact G.X.hom → IsSeparated G.X.hom →
      ∀ (Y : Over Base) (p : Y ⟶ A.X), Etale p.left → Surjective p.left →
      ∀ c : pullback p p ⟶ G.X, Cocycle G p c →
        ∃ N : ℕ, 0 < N ∧ LocallySplit G p c N := by
  sorry

end OMA.S_mo_257917
