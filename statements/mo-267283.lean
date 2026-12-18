import Mathlib

/-!
Source: https://mathoverflow.net/questions/267283

Find the left-to-right length and average height of Gerver's sofa in a
unit-width right-angle hallway. We give the length in elementary functions of Gerver's parameters and a
one-dimensional integral for the average height.
Average height is the mean Lebesgue length of the vertical sections over
the full horizontal span.

The four parameters are the classical values specified by equations (1)–(4)
of Romik (https://arxiv.org/abs/1606.08111). The quantifier ranges over
solutions with the stated positive switching angle. The classical solution
lies in this domain by the exact parameter certificate in Theorem 3.1 of
https://arxiv.org/abs/2610.13955. The radius and rotation path are those of
Gerver's construction, as in FormalConjectures/Wikipedia/MovingSofa.lean.
We express the path using its two outer wall offsets, and extend the radius
by zero to the end of the angle interval.
-/

namespace OMA.S_mo_267283

open Real Set MeasureTheory

noncomputable section

def T : ℝ := π / 2

structure Params where
  a : ℝ
  b : ℝ
  φ : ℝ
  θ : ℝ

def IsGerver (p : Params) : Prop :=
  0 < p.φ ∧ p.φ ≤ p.θ ∧ p.θ ≤ π / 4 ∧ 0 ≤ p.a ∧ 0 ≤ p.b ∧
  p.a * (cos p.θ - cos p.φ) - 2 * p.b * sin p.φ +
    (p.θ - p.φ - 1) * cos p.θ - sin p.θ + cos p.φ + sin p.φ = 0 ∧
  p.a * (3 * sin p.θ + sin p.φ) - 2 * p.b * cos p.φ +
    3 * (p.θ - p.φ - 1) * sin p.θ + 3 * cos p.θ - sin p.φ + cos p.φ = 0 ∧
  p.a * cos p.φ - (sin p.φ + 1 / 2 - cos p.φ / 2 + p.b * sin p.φ) = 0 ∧
  p.a + T - p.φ - p.θ =
    p.b - (p.θ - p.φ) * (1 + p.a) / 2 - (p.θ - p.φ)^2 / 4

def radius (p : Params) (t : ℝ) : ℝ :=
  if t ≤ p.φ then 1 / 2
  else if t ≤ p.θ then (1 + p.a + t - p.φ) / 2
  else if t ≤ T - p.θ then p.a + t - p.φ
  else if t ≤ T - p.φ then
    p.b - (T - t - p.φ) * (1 + p.a) / 2 - (T - t - p.φ)^2 / 4
  else 0

def x (p : Params) (t : ℝ) : ℝ := 1 - ∫ u in t..T, radius p u * cos u

def y (p : Params) (t : ℝ) : ℝ := ∫ u in t..T, radius p u * sin u

def leftEnd (p : Params) : ℝ := 4 * x p 0 - 3

def firstWall (p : Params) (t : ℝ) : ℝ :=
  x p (T - t) * cos t + y p (T - t) * sin t

def secondWall (p : Params) (t : ℝ) : ℝ :=
  y p t * cos t + (x p t - leftEnd p - 1) * sin t

def sofa (p : Params) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (leftEnd p) 1 ∧ q.2 ∈ Icc 0 1 ∧
    ∀ t ∈ Ioo 0 T,
      q.1 * cos t + q.2 * sin t ≤ firstWall p t ∧
      -q.1 * sin t + q.2 * cos t ≤ secondWall p t ∧
      (firstWall p t - 1 ≤ q.1 * cos t + q.2 * sin t ∨
        secondWall p t - 1 ≤ -q.1 * sin t + q.2 * cos t)}

def horizontalLength (S : Set (ℝ × ℝ)) : ℝ :=
  sSup (Prod.fst '' S) - sInf (Prod.fst '' S)

def slice (S : Set (ℝ × ℝ)) (u : ℝ) : Set ℝ := {v | (u, v) ∈ S}

def averageHeight (S : Set (ℝ × ℝ)) : ℝ :=
  (∫ u, (volume (slice S u)).toReal) / horizontalLength S

def clip (v : ℝ) : ℝ := max 0 (min 1 v)

def upper (p : Params) (u : ℝ) : ℝ :=
  sInf ((fun t => clip (min ((firstWall p t - u * cos t) / sin t)
    ((secondWall p t + u * sin t) / cos t))) '' Ioo 0 T)

def lower (p : Params) (u : ℝ) : ℝ :=
  sSup ((fun t => clip (min ((firstWall p t - 1 - u * cos t) / sin t)
    ((secondWall p t - 1 + u * sin t) / cos t))) '' Ioo 0 T)

theorem main : ∀ (p : Params), IsGerver p →
    let L := (2 / 3 : ℝ) * ((2 * p.a + 1) * sin p.φ + 2 * (p.b + 1) * cos p.φ)
    0 < L ∧ horizontalLength (sofa p) = L ∧
    averageHeight (sofa p) =
      (∫ u in Icc (leftEnd p) 1, max 0 (upper p u - lower p u)) / L := by
  sorry

end

end OMA.S_mo_267283
