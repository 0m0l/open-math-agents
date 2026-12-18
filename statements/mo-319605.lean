import Mathlib

/-!
# Three standard étale charts for a cubic

https://mathoverflow.net/questions/319605

For a cubic f whose derivative is a unit modulo f, give a principal open cover of its
zero scheme by explicit standard étale charts, including the coordinate changes.
The leading-coefficient chart uses y = ax. For r = 0, 1 expand f(u+r) as
au³+Bu²+Cu+D. On the open where t = au²+Bu+C is a unit, take y = t.
The inverse there is x = r - D/y.

The chart identities are stated on points over every commutative test algebra.
Thus they give mutually inverse maps on the represented affine schemes, including
over rings with nilpotents. The ideal equality gives the cover, and the unit test on
the target is the standard étale derivative condition. Coprimality is the Bézout
hypothesis in the question. The MathOverflow page has no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_319605

open Polynomial

structure Cubic (R : Type*) where
  a : R
  b : R
  c : R
  d : R

variable {R A : Type*} [CommRing R] [CommRing A]

noncomputable def Cubic.poly (p : Cubic R) : R[X] :=
  C p.a * X ^ 3 + C p.b * X ^ 2 + C p.c * X + C p.d

def Cubic.map (p : Cubic R) (φ : R →+* A) : Cubic A :=
  ⟨φ p.a, φ p.b, φ p.c, φ p.d⟩

noncomputable def Cubic.shift (p : Cubic R) (r : R) : Cubic R :=
  ⟨p.a, p.b + 3 * p.a * r, p.c + 2 * p.b * r + 3 * p.a * r ^ 2, p.poly.eval r⟩

inductive Chart
  | leading
  | atZero
  | atOne

structure Data (R : Type*) [CommRing R] where
  g : R[X]
  y : R[X]
  h : R[X]
  k : R[X]
  num : R[X]

noncomputable def shiftedData (p : Cubic R) (r : R) : Data R :=
  let q := p.shift r
  let u : R[X] := X - C r
  let t := C q.a * u ^ 2 + C q.b * u + C q.c
  ⟨t, t, X ^ 3 - C q.c * X ^ 2 + C (q.b * q.d) * X - C (q.a * q.d ^ 2),
    X, C r * X - C q.d⟩

noncomputable def chartData (p : Cubic R) : Chart → Data R
  | .leading => ⟨C p.a, C p.a * X,
      X ^ 3 + C p.b * X ^ 2 + C (p.a * p.c) * X + C (p.a ^ 2 * p.d), C p.a, X⟩
  | .atZero => shiftedData p 0
  | .atOne => shiftedData p 1

def ChartWorks (p : Cubic R) (s : Data R) : Prop :=
  s.h.Monic ∧
  (∀ x, p.poly.eval x = 0 → IsUnit (s.g.eval x) →
    let y := s.y.eval x
    s.h.eval y = 0 ∧ IsUnit (s.k.eval y) ∧ s.num.eval y = x * s.k.eval y) ∧
  (∀ y, s.h.eval y = 0 → IsUnit (s.k.eval y) →
    let x := s.num.eval y * Ring.inverse (s.k.eval y)
    p.poly.eval x = 0 ∧ IsUnit (s.g.eval x) ∧ s.y.eval x = y ∧ IsUnit (s.h.derivative.eval y))

theorem main : ∀ (R : Type) [CommRing R] (p : Cubic R), p.a ≠ 0 →
    IsCoprime p.poly p.poly.derivative →
    ∀ (A : Type) [CommRing A] (φ : R →+* A),
    let q := p.map φ
    (∀ x, q.poly.eval x = 0 →
      Ideal.span (Set.range (fun i => (chartData q i).g.eval x)) = ⊤) ∧
    ∀ i, ChartWorks q (chartData q i) := by
  sorry

end OMA.S_mo_319605
