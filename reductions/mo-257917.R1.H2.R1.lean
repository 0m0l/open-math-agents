import OMAReductions.R_mo_257917_R1

/-!
Split `mo-257917.R1.H2` into:
- `H1`: proper group schemes `G` (`IsProper G.X.hom`).
- `H2`: non-proper group schemes `G` (`¬ IsProper G.X.hom`).
-/

namespace OMA.R_mo_257917_R1_H2_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_257917 (Base Cocycle LocallySplit product)
open scoped MonoidalCategory

/-- Proper non-vector group schemes `G`. -/
def H1 : Prop :=
  ∀ A : CommGrp (Over Base), IsProper A.X.hom → Smooth A.X.hom →
    GeometricallyConnected A.X.hom →
    ∀ G : Grp (Over Base), IsProper G.X.hom → Smooth G.X.hom →
      QuasiCompact G.X.hom → IsSeparated G.X.hom →
      (¬ ∃ (r : ℕ) (e : G.X ≅ Over.mk (𝔸(Fin r; Base) ↘ Base)),
        ∀ (T : Over Base) (x y : T ⟶ G.X) (i : Fin r),
          (product G x y ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
            (x ≫ e.hom).left.appTop (AffineSpace.coord Base i) +
            (y ≫ e.hom).left.appTop (AffineSpace.coord Base i)) →
      ∀ (Y : Over Base) (p : Y ⟶ A.X), Etale p.left → Surjective p.left →
        ∀ c : pullback p p ⟶ G.X, Cocycle G p c →
          ∃ N : ℕ, 0 < N ∧ LocallySplit G p c N

/-- Non-proper non-vector group schemes `G`. -/
def H2 : Prop :=
  ∀ A : CommGrp (Over Base), IsProper A.X.hom → Smooth A.X.hom →
    GeometricallyConnected A.X.hom →
    ∀ G : Grp (Over Base), ¬ IsProper G.X.hom → Smooth G.X.hom →
      QuasiCompact G.X.hom → IsSeparated G.X.hom →
      (¬ ∃ (r : ℕ) (e : G.X ≅ Over.mk (𝔸(Fin r; Base) ↘ Base)),
        ∀ (T : Over Base) (x y : T ⟶ G.X) (i : Fin r),
          (product G x y ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
            (x ≫ e.hom).left.appTop (AffineSpace.coord Base i) +
            (y ≫ e.hom).left.appTop (AffineSpace.coord Base i)) →
      ∀ (Y : Over Base) (p : Y ⟶ A.X), Etale p.left → Surjective p.left →
        ∀ c : pullback p p ⟶ G.X, Cocycle G p c →
          ∃ N : ℕ, 0 < N ∧ LocallySplit G p c N

theorem main : H1 → H2 → OMA.R_mo_257917_R1.H2 := by
  classical
  intro h1 h2 A hProper hSmooth hConn G hGSmooth hQC hSep hnot Y p hEt hSurj c hc
  by_cases hpG : IsProper G.X.hom
  · exact h1 A hProper hSmooth hConn G hpG hGSmooth hQC hSep hnot Y p hEt hSurj c hc
  · exact h2 A hProper hSmooth hConn G hpG hGSmooth hQC hSep hnot Y p hEt hSurj c hc

end OMA.R_mo_257917_R1_H2_R1
