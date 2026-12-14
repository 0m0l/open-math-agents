import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Strongly invertible Legendrian knots

Source: Carlo Collari and Paolo Lisca, *Strongly Invertible Legendrian Links*,
Conjectures 7.1 and 7.2, https://arxiv.org/html/2311.07974#S7.
Credit: @samuelmichelich

Use the standard contact form dz - y dx and the half-turn about the x-axis from
Section 1. The usual and equivariant Thurston–Bennequin maxima range over all
representatives of the smooth knot type, as in Definition 1.6.

The named smooth knot types use the handed planar diagram codes in
https://katlas.org/wiki/9_42 and Bar-Natan's table
https://katlas.math.toronto.edu/drorbn/AcademicPensieve/2019-09/Dalyell/nb/AllKnots.pdf
for 9_42 and 10_125. The smooth mirror in Conjecture 7.2 reflects one coordinate.
The reversed Legendrian mirror reverses the parametrization after the half-turn.
-/

namespace OMA.S_arxiv_2311_07974

open scoped ContDiff

abbrev Space := Fin 3 → ℝ
abbrev Curve := ℝ → Space

noncomputable def turn : ℝ := 2 * Real.pi

def SameAngle (s t : ℝ) : Prop :=
  ∃ k : ℤ, s = t + (k : ℝ) * turn

def IsKnot (K : Curve) : Prop :=
  Function.Periodic K turn ∧ ContDiff ℝ ∞ K ∧
    (∀ t, deriv K t ≠ 0) ∧
    (∀ s t, K s = K t → SameAngle s t)

def SmoothIsotopic (J K : Curve) : Prop :=
  ∃ F : ℝ × ℝ → Space,
    ContDiff ℝ ∞ F ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, IsKnot (fun s => F (t, s))) ∧
    Set.range (fun s => F (0, s)) = Set.range J ∧
    Set.range (fun s => F (1, s)) = Set.range K

def IsLegendrian (K : Curve) : Prop :=
  IsKnot K ∧ ∀ t, deriv K t 2 = K t 1 * deriv K t 0

def LegendrianIsotopic (J K : Curve) : Prop :=
  ∃ F : ℝ × ℝ → Space,
    ContDiff ℝ ∞ F ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLegendrian (fun s => F (t, s))) ∧
    (∀ s, F (0, s) = J s ∧ F (1, s) = K s)

def halfTurn (x : Space) : Space := ![x 0, -x 1, -x 2]

def IsStronglyInvertible (K : Curve) : Prop :=
  halfTurn '' Set.range K = Set.range K ∧
    ({x ∈ Set.range K | halfTurn x = x} : Set Space).ncard = 2

def reverseMirror (K : Curve) : Curve := fun t => halfTurn (K (-t))

def smoothMirror (K : Curve) : Curve := fun t => ![-K t 0, K t 1, K t 2]

def det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

def projection (K : Curve) (t : ℝ) : ℝ × ℝ := (K t 0, K t 1)

def Crossing (K : Curve) (s t : ℝ) : Prop :=
  ¬ SameAngle s t ∧ projection K s = projection K t ∧ K s 2 < K t 2

def IsRegularProjection (K : Curve) : Prop :=
  (∀ t, deriv (projection K) t ≠ 0) ∧
  ∀ s t, Crossing K s t →
    det (deriv (projection K) t) (deriv (projection K) s) ≠ 0 ∧
    (∀ u, projection K u = projection K s → SameAngle u s ∨ SameAngle u t)

/-- A PD entry lists the four adjacent arcs counterclockwise from the incoming
under-strand. Arcs are numbered consecutively, with arc one ending at pass zero. -/
abbrev PDEntry := ℕ × ℕ × ℕ × ℕ

noncomputable def entry (K : Curve) {n : ℕ} (times : Fin n → ℝ) (i j : Fin n) : PDEntry :=
  let underIn := i.val + 1
  let underOut := (i.val + 1) % n + 1
  let overIn := j.val + 1
  let overOut := (j.val + 1) % n + 1
  if 0 < det (deriv (projection K) (times j)) (deriv (projection K) (times i)) then
    (underIn, overOut, underOut, overIn)
  else
    (underIn, overIn, underOut, overOut)

def HasPD (K : Curve) (code : List PDEntry) : Prop :=
  IsKnot K ∧ IsRegularProjection K ∧
    ∃ times : Fin (2 * code.length) → ℝ,
      StrictMono times ∧ (∀ i, times i ∈ Set.Ioo 0 turn) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) turn, ∀ t ∈ Set.Ico (0 : ℝ) turn, Crossing K s t →
        ∃ i j, s = times i ∧ t = times j ∧ entry K times i j ∈ code) ∧
      (∀ p ∈ code, ∃ i j, Crossing K (times i) (times j) ∧ entry K times i j = p)

def pd942 : List PDEntry :=
  [(1,4,2,5), (5,10,6,11), (3,9,4,8), (9,3,10,2), (16,12,17,11),
   (14,7,15,8), (6,15,7,16), (18,14,1,13), (12,18,13,17)]

def pd10125 : List PDEntry :=
  [(1,4,2,5), (3,8,4,9), (5,14,6,15), (20,16,1,15), (16,10,17,9),
   (18,12,19,11), (10,18,11,17), (12,20,13,19), (13,6,14,7), (7,2,8,3)]

def Is942 (K : Curve) : Prop :=
  ∃ D : Curve, HasPD D pd942 ∧ SmoothIsotopic K D

def IsMirror10125 (K : Curve) : Prop :=
  ∃ D : Curve, HasPD D pd10125 ∧ SmoothIsotopic K (smoothMirror D)

def triple (a b c : Space) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

noncomputable def euclideanLength (v : Space) : ℝ :=
  Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)

noncomputable def gaussLink (J K : Curve) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ s in 0..turn, ∫ t in 0..turn,
    triple (J s - K t) (deriv J s) (deriv K t) / euclideanLength (J s - K t) ^ 3

/-- Reeb push-off gives the contact framing linking number. Along a Legendrian
knot the Reeb direction is homotopic in the normal bundle to a contact normal. -/
def HasTB (K : Curve) (b : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
    let pushed : Curve := fun t => K t + ![0, 0, ε]
    Disjoint (Set.range K) (Set.range pushed) ∧ gaussLink K pushed = (b : ℝ)

def ordinaryTB942 : Set ℤ := {b | ∃ K : Curve, IsLegendrian K ∧ Is942 K ∧ HasTB K b}

def equivariantTB942 : Set ℤ :=
  {b | ∃ K : Curve, IsLegendrian K ∧ Is942 K ∧ IsStronglyInvertible K ∧ HasTB K b}

theorem main :
    (∃ equivariant usual : ℤ, IsGreatest equivariantTB942 equivariant ∧
      IsGreatest ordinaryTB942 usual ∧ equivariant < usual) ∧
    (∀ K : Curve, IsLegendrian K → IsMirror10125 K → HasTB K (-6) →
      LegendrianIsotopic K (reverseMirror K) ∧
      ¬ ∃ J : Curve, IsStronglyInvertible J ∧ LegendrianIsotopic K J) := by
  sorry

end OMA.S_arxiv_2311_07974
