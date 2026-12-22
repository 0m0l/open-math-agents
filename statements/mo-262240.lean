import Mathlib

/-!
Source: https://mathoverflow.net/questions/262240

Let X and Y be smooth transverse cubic and quadric hypersurfaces in complex
projective four-space, with equations f and g. The question asks why the
normal bundle condition for a semistable smoothing does not prevent their
union from smoothing to a quintic.

We formalize the pencil in the answer. There is a smooth quintic with
equation w for which fg + t w gives a flat family with central fiber X ∪ Y
and smooth quintic fibers outside a finite set of parameters. Its total
space is singular over t = 0 precisely where f, g and w all vanish, and
this locus is nonempty. Thus the smoothing has singular total space.

Points of projective space are tested on nonzero homogeneous coordinate
vectors. The singularity predicates use the hypersurface Jacobian criterion.
In the pencil, the additional derivative in the parameter direction is w.
Flatness is expressed on the homogeneous coordinate algebra over ℂ[t];
it gives flatness on relative Proj by homogeneous localization and taking
the degree-zero direct summand. The normal bundle obstruction in the
question concerns smooth total space, which fails for this pencil.
-/

namespace OMA.S_mo_262240

open MvPolynomial

abbrev Point := Fin 5 → ℂ
abbrev Equation := MvPolynomial (Fin 5) ℂ

def SmoothEquation (h : Equation) : Prop :=
  h ≠ 0 ∧ ∀ x : Point, x ≠ 0 → eval x h = 0 →
    ∃ i : Fin 5, eval x (pderiv i h) ≠ 0

def Transverse (f g : Equation) : Prop :=
  ∀ x : Point, x ≠ 0 → eval x f = 0 → eval x g = 0 →
    LinearIndependent ℂ
      ![fun i : Fin 5 => eval x (pderiv i f), fun i : Fin 5 => eval x (pderiv i g)]

noncomputable def fiber (f g w : Equation) (t : ℂ) : Equation :=
  f * g + C t * w

noncomputable def totalEquation (f g w : Equation) :
    MvPolynomial (Fin 5) (Polynomial ℂ) :=
  map Polynomial.C (f * g) + C Polynomial.X * map Polynomial.C w

def CentralSingular (f g w : Equation) (x : Point) : Prop :=
  eval x (fiber f g w 0) = 0 ∧
  (∀ i : Fin 5, eval x (pderiv i (fiber f g w 0)) = 0) ∧ eval x w = 0

theorem main :
    ∀ (f g : Equation), f.IsHomogeneous 3 → g.IsHomogeneous 2 →
      SmoothEquation f → SmoothEquation g → Transverse f g →
    ∃ w : Equation, w.IsHomogeneous 5 ∧ SmoothEquation w ∧
      Module.Flat (Polynomial ℂ)
        (MvPolynomial (Fin 5) (Polynomial ℂ) ⧸ Ideal.span {totalEquation f g w}) ∧
      (∀ t : ℂ, (fiber f g w t).IsHomogeneous 5 ∧ fiber f g w t ≠ 0) ∧
      (∀ x : Point, x ≠ 0 →
        (eval x (fiber f g w 0) = 0 ↔ eval x f = 0 ∨ eval x g = 0)) ∧
      {t : ℂ | ¬ SmoothEquation (fiber f g w t)}.Finite ∧
      (∀ x : Point, x ≠ 0 →
        (CentralSingular f g w x ↔ eval x f = 0 ∧ eval x g = 0 ∧ eval x w = 0)) ∧
      (∃ x : Point, x ≠ 0 ∧ CentralSingular f g w x) := by
  sorry

end OMA.S_mo_262240
