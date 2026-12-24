import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexamples to the signed Euler inequality with ample canonical bundle
Source: https://mathoverflow.net/questions/460726/sign-of-the-euler-characteristic-of-a-variety-of-general-type
Credit: @Cameron-Lyons

We give explicit threefolds. Here are the projective construction and
the formulas translating the question into coordinates. Work on
B = (ℙ¹)^3. Write L_i = O(d_i) from the ith factor with d_i ≥ 2.
On the bundle P of lines in ⨁ L_i use homogeneous coordinates w_i and
write h = c₁(O_P(1)). Put s_i = X_i^(4d_i) - Y_i^(4d_i).
Take the incidence locus where s belongs to the line spanned by
(w₁⁴,w₂⁴,w₃⁴). Thus it is the zero scheme of the induced section of
Q = (⨁ L_i^4) / O_P(-4), of rank two. Permute the three indices to
put a nonzero w first, then set w₁ = 1. In each base chart the sections
are z^(4d)-1 up to a nonzero factor (±1). These are the charts below.

* We check surjectivity of the actual complex derivative on every chart.
  Thus the dimension is five minus two. The projection is finite away
  from the common zero set, with fibre ℙ² over those finitely many points.
  Every component therefore dominates B. They cannot be disjoint since
  the fibre over a common zero is connected. This gives a smooth
  connected projective threefold.
* By adjunction K = h + Σ (3d_i-2)x_i where x_i are the point classes.
  Its ambient sections are linear in w, with the coefficient of w_j
  of multidegree 3d_i-2-δ_ij d_i. On every normalized chart we verify
  that their ratios include all five coordinates. The denominator
  monomial uses the chosen homogeneous coordinates to positive powers
  and w₁, so its nonvanishing set is exactly this chart. Thus the linear
  system embeds P. Its restriction is very ample, hence nef and big.
* Top Chern class and Euler characteristic are calculated in two ways.
  The projective bundle relation is ∏ (h + d_i x_i) = 0. The fundamental
  class is c₂(Q). By the relative Euler and normal sequences the total
  tangent class on the locus is the restriction of
  ∏ (1 + (2-4d_i)x_i) · ∏ (1+h+d_i x_i) · (1-4h).
  The first product combines c(TB) with the inverse of c(⨁ L_i^4),
  using x_i²=0. Expand in degree three in tangentTop below. The
  projective bundle formula integrates h²xyz to one. Apply complex
  Gauss–Bonnet. Independently stratify B by vanishing of the s_i.
  With k nonzero entries the map there is a covering of degree
  4^(k-1) when k>0 (local fourth roots). At k=0 the fibre has Euler
  number three. Use additivity and multiplicativity of the compactly
  supported Euler characteristic. In dimension three the proposed
  sign would require a strictly negative answer.
-/

namespace OMA.S_mo_460726

open Function Set
open scoped Classical BigOperators Topology

noncomputable section

abbrev Point := Fin 5 → ℂ

def branch (a : ℕ) (v z : ℂ) := v * (z ^ (4*a) - 1)

def chart (a b c : ℕ) (l m n : ℂ) (p : Point) : ℂ × ℂ :=
  (branch b m (p 1) - branch a l (p 0) * (p 3)^4,
   branch c n (p 2) - branch a l (p 0) * (p 4)^4)

def exponent (d : Fin 3 → ℕ) (j i : Fin 3) :=
  3 * d i - 2 - if i = j then d i else 0

def canonicalSections (d : Fin 3 → ℕ) : Set (Point → ℂ) :=
  {f | ∃ (j : Fin 3) (k : Fin 3 → ℕ), (∀ i, k i ≤ exponent d j i) ∧
    ∀ p : Point, f p = ![1,p 3,p 4] j * ∏ i : Fin 3, p i.castSucc.castSucc ^ k i}

def sheet (A B C : ℂ) := {p : ℂ × ℂ // B = A * p.1^4 ∧ C = A * p.2^4}

def zeros (a : ℕ) := Nat.card {x : ℂ // branch a 1 x = 0}

def stratified (a b c : ℕ) : ℤ :=
  let i : ℤ := zeros a
  let j : ℤ := zeros b
  let k : ℤ := zeros c
  16*(2-i)*(2-j)*(2-k) +
  4*(i*(2-j)*(2-k) + (2-i)*j*(2-k) + (2-i)*(2-j)*k) +
  (i*j*(2-k) + i*(2-j)*k + (2-i)*j*k) + 3*i*j*k

variable {R : Type} [CommRing R]

def fundamental (a b c x y z h : R) :=
  16 * (h^2 + (a*x+b*y+c*z)*h + a*b*x*y+a*c*x*z+b*c*y*z)

def canonical (a b c x y z h : R) :=
  h + (3*a-2)*x + (3*b-2)*y + (3*c-2)*z

def tangentTop (a b c x y z h : R) :=
  let u := (2-4*a)*x
  let v := (2-4*b)*y
  let w := (2-4*c)*z
  let s := a*x+b*y+c*z
  let t := a*b*x*y+a*c*x*z+b*c*y*z
  u*v*w + (u*v+u*w+v*w)*(s-h) +
    (u+v+w)*(-9*h^2-2*h*s+t) - 4*h*(3*h^2+2*h*s+t)

theorem main :
    (∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c →
      ∀ l m n : ℂ, l ≠ 0 → m ≠ 0 → n ≠ 0 →
      ∀ p, chart a b c l m n p = 0 → Surjective (fderiv ℂ (chart a b c l m n) p)) ∧
    (∀ d : Fin 3 → ℕ, (∀ i, 2 ≤ d i) →
      (∀ i j, 1 ≤ exponent d j i) ∧ (fun _ => 1) ∈ canonicalSections d ∧
      ∀ j, (fun p => p j) ∈ canonicalSections d) ∧
    (∀ a : ℕ, 2 ≤ a → zeros a = 4*a) ∧
    (∀ A B C : ℂ, A ≠ 0 → Nat.card (sheet A B C) =
      (if B = 0 then 1 else 4) * (if C = 0 then 1 else 4)) ∧
    (∀ (d : ℕ), 2 ≤ d → stratified 2 2 d = 512 - 64*(d : ℤ)) ∧
    (∀ (A : Type) [CommRing A] (x y z h d : A),
      x^2 = 0 → y^2 = 0 → z^2 = 0 → (h+2*x)*(h+2*y)*(h+d*z) = 0 →
      fundamental 2 2 d x y z h * tangentTop 2 2 d x y z h = (512-64*d)*h^2*x*y*z ∧
      fundamental 2 2 d x y z h * canonical 2 2 d x y z h ^ 3 = (4544*d-3072)*h^2*x*y*z) ∧
    stratified 2 2 2 = 384 ∧ (0 : ℤ) < stratified 2 2 2 ∧ stratified 2 2 8 = 0 := by
  sorry

end

end OMA.S_mo_460726
