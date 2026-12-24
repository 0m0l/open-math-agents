import OMAStatements.S_mo_257917

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_257917_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_257917 (Base Cocycle LocallySplit product)
open scoped MonoidalCategory

/-
The vector-group condition is an isomorphism over the base to affine space
with addition in every coordinate. The condition on all test schemes specifies
the group law, not just the underlying variety.

For the first branch, [1] is the identity. Over an affine open U, choose
finitely many affine opens of Y ×_A U whose images cover U: the images are
open by étaleness and U is quasi-compact. Their disjoint union W is affine,
and W → U is faithfully flat. On the nerve of W → U the vector coordinates
of the restricted cocycle satisfy the degree-one Amitsur equation. The
Amitsur complex is contracted after tensoring with the covering algebra
(the base-changed cover has a section), so faithful flatness gives exactness
before tensoring. Coordinatewise this gives b on W with
b(w₁) + c(w₁,w₂) = b(w₂). On W ×_U (Y ×_A U), use b(w) + c(w,y).
The cocycle equation makes this independent of w on the double overlap, so
it descends by the étale sheaf property to Y ×_A U. The same equation gives
the coboundary identity there. No properness or connectedness is needed
in this branch.
-/

def H1 : Prop :=
  ∀ (A : CommGrp (Over Base)) (G : Grp (Over Base)),
    (∃ (r : ℕ) (e : G.X ≅ Over.mk (𝔸(Fin r; Base) ↘ Base)),
      ∀ (T : Over Base) (x y : T ⟶ G.X) (i : Fin r),
        (product G x y ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
          (x ≫ e.hom).left.appTop (AffineSpace.coord Base i) +
          (y ≫ e.hom).left.appTop (AffineSpace.coord Base i)) →
    ∀ (Y : Over Base) (p : Y ⟶ A.X), Etale p.left → Surjective p.left →
      ∀ c : pullback p p ⟶ G.X, Cocycle G p c → LocallySplit G p c 1

def H2 : Prop :=
  ∀ A : CommGrp (Over Base), IsProper A.X.hom → Smooth A.X.hom →
    GeometricallyConnected A.X.hom →
    ∀ G : Grp (Over Base), Smooth G.X.hom → QuasiCompact G.X.hom → IsSeparated G.X.hom →
      (¬ ∃ (r : ℕ) (e : G.X ≅ Over.mk (𝔸(Fin r; Base) ↘ Base)),
        ∀ (T : Over Base) (x y : T ⟶ G.X) (i : Fin r),
          (product G x y ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
            (x ≫ e.hom).left.appTop (AffineSpace.coord Base i) +
            (y ≫ e.hom).left.appTop (AffineSpace.coord Base i)) →
      ∀ (Y : Over Base) (p : Y ⟶ A.X), Etale p.left → Surjective p.left →
        ∀ c : pullback p p ⟶ G.X, Cocycle G p c →
          ∃ N : ℕ, 0 < N ∧ LocallySplit G p c N

theorem main : H1 → H2 → type_of% @OMA.S_mo_257917.main := by
  classical
  intro hAdd hOther A hProper hSmooth hConn G hGSmooth hQC hSep Y p hEt hSurj c hc
  by_cases hv : ∃ (r : ℕ) (e : G.X ≅ Over.mk (𝔸(Fin r; Base) ↘ Base)),
      ∀ (T : Over Base) (x y : T ⟶ G.X) (i : Fin r),
        (product G x y ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
          (x ≫ e.hom).left.appTop (AffineSpace.coord Base i) +
          (y ≫ e.hom).left.appTop (AffineSpace.coord Base i)
  · exact ⟨1, Nat.zero_lt_succ 0, hAdd A G hv Y p hEt hSurj c hc⟩
  · exact hOther A hProper hSmooth hConn G hGSmooth hQC hSep hv Y p hEt hSurj c hc

end OMA.R_mo_257917_R1
