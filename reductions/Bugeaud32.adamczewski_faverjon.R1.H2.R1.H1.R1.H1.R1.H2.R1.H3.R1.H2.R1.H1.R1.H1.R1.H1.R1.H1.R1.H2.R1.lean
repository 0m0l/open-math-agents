import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Nishioka lower bound: transcendence basis and independence of values

Sub-reduction of the Nishioka lower bound along a regular orbit, from
B. Adamczewski and C. Faverjon, Mahler's method in several variables and finite automata,
arXiv:2012.08283, and K. Nishioka, Algebraic independence of Mahler functions and their
values, Tohoku Math. J. 48 (1996).

`main` proves the cardinal chain. Two facts remain.
1. `H1` (transcendence basis inside a finite family): the transcendence degree of finitely
   many series over the rational functions is at most the size of some subfamily that is
   algebraically independent over the rational functions.
2. `H2` (Nishioka, subfamily form): if a subfamily of the series of a regular Mahler system
   is algebraically independent over the rational functions, then its values are
   algebraically independent over the algebraic numbers at infinitely many orbit points.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Polynomial Filter
open scoped Topology Cardinal

private noncomputable abbrev K := algebraicClosure ℚ ℂ
private abbrev PS (ι : Type) := MvPowerSeries ι K
private abbrev RationalFunctions (ι : Type) := FractionRing (MvPolynomial ι K)

private noncomputable instance (ι : Type) : Algebra (RationalFunctions ι) (FractionRing (PS ι)) :=
  let g := (algebraMap (PS ι) (FractionRing (PS ι))).comp
    (MvPolynomial.coeToMvPowerSeries.ringHom (σ := ι) (R := K))
  (IsFractionRing.lift (g := g)
    ((IsFractionRing.injective (PS ι) (FractionRing (PS ι))).comp
      (MvPolynomial.coe_injective ι K))).toAlgebra

private noncomputable def functionDegree {ι η : Type} (f : η → PS ι) : Cardinal :=
  Algebra.trdeg (RationalFunctions ι)
    (IntermediateField.adjoin (RationalFunctions ι)
      (Set.range (fun t => algebraMap (PS ι) (FractionRing (PS ι)) (f t))))

private noncomputable def valueDegree {η : Type} (v : η → ℂ) : Cardinal :=
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range v))

private noncomputable def coeffSeries (a : ℕ → ℕ) : PS Unit :=
  fun d => (a (d ()) : K)

/-- A finite family of series has a subfamily, algebraically independent over the rational
functions, whose size bounds the transcendence degree of the family. -/
def H1 : Prop :=
  ∀ (m : ℕ) (f : Fin m → PS Unit), ∃ J : Set (Fin m),
    AlgebraicIndependent (RationalFunctions Unit)
      (fun j : J => algebraMap (PS Unit) (FractionRing (PS Unit)) (f j)) ∧
    functionDegree f ≤ #J

/-- Nishioka's theorem in subfamily form along a regular orbit: series of a regular Mahler
system that are algebraically independent over the rational functions have algebraically
independent values at infinitely many orbit points. -/
def H2 : Prop :=
  ∀ (q : ℕ) (β : ℚ) (m B : ℕ) (a : Fin m → ℕ → ℕ) (D : Polynomial ℚ)
    (A : Matrix (Fin m) (Fin m) (Polynomial ℚ)) (J : Set (Fin m)),
    let G := fun j (z : ℂ) => ∑' n : ℕ, (a j n : ℂ) * z ^ n
    2 ≤ q → (0 < β ∧ β < 1) →
    (∀ j n, a j n ≤ B) →
    (∀ j (z : ℂ), ‖z‖ < 1 → aeval z D * G j (z ^ q) =
      ∑ t, aeval z (A j t) * G t z) →
    (∀ k, D.eval (β ^ (q ^ k)) ≠ 0 ∧ A.det.eval (β ^ (q ^ k)) ≠ 0) →
    AlgebraicIndependent (RationalFunctions Unit)
      (fun j : J => algebraMap (PS Unit) (FractionRing (PS Unit)) (coeffSeries (a j))) →
    ∃ᶠ n in atTop, AlgebraicIndependent K (fun j : J => G j ((β ^ (q ^ n) : ℚ) : ℂ))

theorem main : H1 → H2 →
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q β m B a D A G hq hβ hB hstep hreg
  change ∃ᶠ n in atTop, functionDegree (fun j => coeffSeries (a j)) ≤
    valueDegree (fun j => G j ((β ^ (q ^ n) : ℚ) : ℂ))
  obtain ⟨J, hJ, hle⟩ := h1 m (fun j => coeffSeries (a j))
  have hf := h2 q β m B a D A J hq hβ hB hstep hreg hJ
  refine hf.mono fun n hn => le_trans hle ?_
  let M := IntermediateField.adjoin K (Set.range (fun j => G j ((β ^ (q ^ n) : ℚ) : ℂ)))
  let u : J → M := fun j =>
    ⟨G j ((β ^ (q ^ n) : ℚ) : ℂ), IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
  have hu : AlgebraicIndependent K u := AlgebraicIndependent.of_comp M.val hn
  exact hu.cardinalMk_le_trdeg

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
