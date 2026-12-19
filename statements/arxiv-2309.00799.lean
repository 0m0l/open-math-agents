import Mathlib

/-!
# The four-line invariant for the conic Kahan map

Source: https://arxiv.org/abs/2309.00799
Gubbiotti, McLaren and Quispel, Section 3.5, equations (82), (87) and (89).

The conic case highlighted in the abstract admits an invariant given by the
product of the equations of two opposite sides of its quadrilateral of
indeterminacy points divided by the product for the other two sides.

Formalization notes:
* Work in the complex affine plane used for the pencil, with coordinates
  `z = s h x / 2` and `u = h (c y + b x + e) / 2`, where
  `s² = b² - a c` and `w = h (c d - b e) / (2 s)`.
  This change of coordinates is invertible when `c h s ≠ 0`, as required
  by the formulas for the four points in (87). Substitution in (82)
  gives `Step` below.
* The four points are distinct when `w² ≠ 1`. The theorem identifies
  the intersection of each pair of successive sides and checks the vanishing
  of the forward or backward Cramer numerators and denominator there.
* The invariant is the line ratio (89) in these coordinates. Its equality
  across a step is asserted wherever the forward map and both evaluations of
  the quotient are defined. Nonconstancy is on the domain of the quotient.
-/

namespace OMA.S_arxiv_2309_00799

noncomputable section

abbrev Point := ℂ × ℂ

def Step (w : ℂ) (p q : Point) : Prop :=
  q.1 - p.1 = p.1 * q.2 + q.1 * p.2 ∧
    q.2 - p.2 = 2 * p.1 * q.1 - w * (p.1 + q.1)

def forwardDen (w : ℂ) (p : Point) : ℂ :=
  1 - p.2 + w * p.1 - 2 * p.1 ^ 2

def forwardNumZ (w : ℂ) (p : Point) : ℂ :=
  p.1 * (1 + p.2 - w * p.1)

def forwardNumU (w : ℂ) (p : Point) : ℂ :=
  (1 - p.2) * (p.2 - w * p.1) - p.1 * (w - 2 * p.1)

def Indeterminate (w : ℂ) (p : Point) : Prop :=
  forwardDen w p = 0 ∧ forwardNumZ w p = 0 ∧ forwardNumU w p = 0

def line12 (w : ℂ) (p : Point) : ℂ := p.2 + p.1 - w
def line23 (w : ℂ) (p : Point) : ℂ := p.2 - w * p.1 + 1
def line34 (w : ℂ) (p : Point) : ℂ := p.2 - p.1 + w
def line41 (w : ℂ) (p : Point) : ℂ := p.2 + w * p.1 - 1

def lineDen (w : ℂ) (p : Point) : ℂ := line23 w p * line41 w p
def lineRatio (w : ℂ) (p : Point) : ℂ := line12 w p * line34 w p / lineDen w p

theorem main : ∀ w : ℂ, w ^ 2 ≠ 1 →
    let b1 : Point := (-1, 1 + w)
    let b2 : Point := (1, w - 1)
    let b3 : Point := (-1, -w - 1)
    let b4 : Point := (1, 1 - w)
    (∀ p : Point,
      ((line41 w p = 0 ∧ line12 w p = 0) ↔ p = b1) ∧
      ((line12 w p = 0 ∧ line23 w p = 0) ↔ p = b2) ∧
      ((line23 w p = 0 ∧ line34 w p = 0) ↔ p = b3) ∧
      ((line34 w p = 0 ∧ line41 w p = 0) ↔ p = b4)) ∧
    (Indeterminate w (b1.1, -b1.2) ∧ Indeterminate w b2 ∧
      Indeterminate w b3 ∧ Indeterminate w (b4.1, -b4.2)) ∧
    (∀ p q : Point, Step w p q → forwardDen w p ≠ 0 →
      lineDen w p ≠ 0 → lineDen w q ≠ 0 → lineRatio w q = lineRatio w p) ∧
    ∃ p q : Point, lineDen w p ≠ 0 ∧ lineDen w q ≠ 0 ∧ lineRatio w p ≠ lineRatio w q := by
  sorry

end

end OMA.S_arxiv_2309_00799
