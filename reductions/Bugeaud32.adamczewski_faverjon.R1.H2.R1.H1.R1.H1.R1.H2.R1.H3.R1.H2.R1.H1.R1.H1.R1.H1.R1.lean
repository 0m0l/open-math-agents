import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Diagonal specialization: Nishioka in each block, purity across blocks

Sub-reduction of the diagonal specialization step in the common-order purity theorem of
B. Adamczewski and C. Faverjon, Mahler's method in several variables and finite automata,
arXiv:2012.08283, Sections 2 and 9.

The target says that, at a regular point with multiplicatively independent coordinates,
the transcendence degree of all values equals the transcendence degree of the functions in
separate variables. We split it into three independent facts.
1. `H1` (one block, Nishioka 1990): for one Mahler system at a regular rational point of
   `(0, 1)`, the transcendence degree of the values over the algebraic numbers equals the
   transcendence degree of the series over the rational functions.
2. `H2` (purity of values, Adamczewski and Faverjon): at multiplicatively independent
   regular points, the transcendence degree of all values is the sum of the block degrees.
3. `H3` (separated variables, Lemma 9.2): transcendence degrees of formal series in
   separate variables add.

`main` chains the three equalities.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Polynomial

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

private noncomputable def liftSeries {ι : Type} (i : ι) (f : PS Unit) : PS ι :=
  MvPowerSeries.rename (fun _ : Unit => i) f

private noncomputable def coeffSeries (a : ℕ → ℕ) : PS Unit :=
  fun d => (a (d ()) : K)

/-- One Mahler system at a regular point (Nishioka 1990, Philippon 2015): the values have
the same transcendence degree over the algebraic numbers as the series have over the
rational functions. -/
def H1 : Prop :=
  ∀ (q : ℕ) (β : ℚ) (m B : ℕ) (a : Fin m → ℕ → ℕ) (D : Polynomial ℚ)
    (A : Matrix (Fin m) (Fin m) (Polynomial ℚ)),
    let G := fun j (z : ℂ) => ∑' n : ℕ, (a j n : ℂ) * z ^ n
    2 ≤ q → (0 < β ∧ β < 1) →
    (∀ j n, a j n ≤ B) →
    (∀ j (z : ℂ), ‖z‖ < 1 → aeval z D * G j (z ^ q) =
      ∑ t, aeval z (A j t) * G t z) →
    (∀ k, D.eval (β ^ (q ^ k)) ≠ 0 ∧ A.det.eval (β ^ (q ^ k)) ≠ 0) →
    valueDegree (fun j => G j (β : ℂ)) = functionDegree (fun j => coeffSeries (a j))

/-- Purity of values at multiplicatively independent regular points (Adamczewski and
Faverjon, equal-power case): the transcendence degree of all values is the sum of the
transcendence degrees of the separate blocks. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ℕ) (β : ι → ℚ) (m B : ι → ℕ)
    (a : ∀ i, Fin (m i) → ℕ → ℕ) (D : ι → Polynomial ℚ)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (Polynomial ℚ)),
    let G := fun i j (z : ℂ) => ∑' n : ℕ, (a i j n : ℂ) * z ^ n
    2 ≤ q → (∀ i, 0 < β i ∧ β i < 1) →
    (∀ e : ι → ℤ, (∏ i, (β i : ℝ) ^ e i) = 1 → ∀ i, e i = 0) →
    (∀ i j n, a i j n ≤ B i) →
    (∀ i j (z : ℂ), ‖z‖ < 1 → aeval z (D i) * G i j (z ^ q) =
      ∑ t, aeval z (A i j t) * G i t z) →
    (∀ i k, (D i).eval (β i ^ (q ^ k)) ≠ 0 ∧
      (A i).det.eval (β i ^ (q ^ k)) ≠ 0) →
    valueDegree (fun p : Σ i, Fin (m i) => G p.1 p.2 (β p.1 : ℂ)) =
      Cardinal.sum (fun i => valueDegree (fun j => G i j (β i : ℂ)))

/-- Transcendence degrees add for formal series in separate variables
(Adamczewski and Faverjon, Lemma 9.2, one variable per block). -/
def H3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (f : ∀ i, Fin (m i) → PS Unit),
    functionDegree (fun p : Σ i, Fin (m i) => liftSeries p.1 (f p.1 p.2)) =
      Cardinal.sum (fun i => functionDegree (f i))

theorem main : H1 → H2 → H3 →
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 ι _ q β m B a D A G hq hβ hind hB hstep hreg
  change valueDegree (fun p : Σ i, Fin (m i) => G p.1 p.2 (β p.1 : ℂ)) =
    functionDegree (fun p : Σ i, Fin (m i) => liftSeries p.1 (coeffSeries (a p.1 p.2)))
  calc
    _ = Cardinal.sum (fun i => valueDegree (fun j => G i j (β i : ℂ))) :=
      h2 ι q β m B a D A hq hβ hind hB hstep hreg
    _ = Cardinal.sum (fun i => functionDegree (fun j => coeffSeries (a i j))) :=
      congrArg Cardinal.sum (funext fun i =>
        h1 q (β i) (m i) (B i) (a i) (D i) (A i) hq (hβ i) (hB i) (hstep i) (hreg i))
    _ = _ := (h3 ι m (fun i j => coeffSeries (a i j))).symm

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
