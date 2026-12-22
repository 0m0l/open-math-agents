import Mathlib

/-!
# An asymmetric minimal disk in hyperbolic three-space

Source: https://mathoverflow.net/questions/457971/asymmetric-minimal-surfaces-in-h3
Credit: @Cameron-Lyons

Use the fundamental forms representation of a minimal chart. In a
conformal coordinate z on the open unit disk write h = 4 |dz|² / f,
f = (1 − |z|²)². The two forms are exp(−2 f P) h and Re(q dz²).
Their compatibility is the scalar Gauss equation below and holomorphy
of q. The frame is normalized at zero, so there is no choice of
immersion to be made. Coordinate values are obtained by linear frame
transport, and integration uses just the first form.

We specify a convergent power series chart, i.e. give Gauss compatibility
coefficient by coefficient. Use independent variables x,y for z and its
conjugate. Write P = Σ Pₙ t^(n+1), A = (exp(2 f P) − 1)/(2 f),
B = (1 − exp(−2 f P))/(2 f) with the same indexing. Use t = 1/2.
The auxiliary parameter scales the squared differential by 2 t.
Differentiating the two exponentials in t gives the recurrences in row.
On polynomials (2 − f ∂x∂y)(f P) = (1−xy)³ L(P). Thus Gauss is
  L(P) = (1−xy) [2 (P − B)/f + t q(x) q*(y) (1 + 2 f A)/8].
The operator L is given on individual monomials in lin. The finite
coefficient algorithm and the geometric error bound are part of the
conclusion. In particular this representation requires no nonlinear PDE
oracle or unknown boundary values. The series can be differentiated
inside the bidisk by normal convergence.

We certify asymmetry by three differently ordered umbilics. Every
symmetry acts by a conformal or anticonformal disk automorphism on
the chart, fixing each marked point. The global size certificate uses
the hyperboloid model. Along any unit speed intrinsic geodesic from
the chosen origin take d = h₀ − 2 w, with h₀ the time component and
w the component in the initial normal direction. Its normal acceleration
error e satisfies 64 e² ≤ d² + 3 by the principal curvature bound.
The upper half-space coordinates are (1,Y,Z)/(h₀ − w). This certificate
gives y² + z² ≤ 4. The question's ellipse is an illustration, not
prescribed boundary data.
-/

namespace OMA.S_mo_457971

open Set Function Filter
open scoped Classical BigOperators Topology

noncomputable section

structure Term where
  i : ℕ
  j : ℕ
  c : ℂ

abbrev Pol := List Term

def val (p : Pol) (x y : ℂ) : ℂ :=
  (p.map fun m => m.c * (x ^ m.i * y ^ m.j)).sum

def mass (p : Pol) : ℝ := (p.map fun m => ‖m.c‖).sum

def lin (p : Pol) (x y : ℂ) : ℂ :=
  (p.map fun m => m.c * ((((m.i : ℂ) + 2) * (m.j + 2)) * (x ^ m.i * y ^ m.j) -
    (m.i : ℂ) * m.j * (x ^ (m.i - 1) * y ^ (m.j - 1)))).sum

def mul (p r : Pol) : Pol :=
  p.flatMap fun a => r.map fun b => ⟨a.i + b.i, a.j + b.j, a.c * b.c⟩

def scale (k : ℂ) (p : Pol) : Pol := p.map fun a => ⟨a.i, a.j, k * a.c⟩

def mon (i j : ℕ) (c : ℂ) : Pol := [⟨i, j, c⟩]

def mixed (p : Pol) (x y : ℂ) : ℂ :=
  (p.map fun m => m.c * ((m.i : ℂ) * m.j * (x ^ (m.i - 1) * y ^ (m.j - 1)))).sum

def disk : Pol := [⟨0, 0, 1⟩, ⟨1, 1, -1⟩]

def f : Pol := [⟨0, 0, 1⟩, ⟨1, 1, -2⟩, ⟨2, 2, 1⟩]

def q (z : ℂ) := z * (2*z - 1)^2 * (2*z - Complex.I)^3 / 4096
def qStar (z : ℂ) := z * (2*z - 1)^2 * (2*z + Complex.I)^3 / 4096

def cubic (p : Pol) := mul (mul p p) p
def hopf (i j : ℕ) (c : ℂ) :=
  let a := mon i j 2 ++ mon 0 0 (-1)
  let b := mon i j 2 ++ mon 0 0 c
  scale (1/4096) (mul (mul (mon i j 1) (mul a a)) (cubic b))

def source := scale (1/8) (mul (hopf 1 0 (-Complex.I)) (hopf 0 1 Complex.I))

def inverseTerm : ℕ → ℕ → ℂ → Pol
  | 0, j, c => mon 0 j (c / (2 * (j + 2)))
  | i+1, 0, c => mon (i+1) 0 (c / (((i : ℂ) + 3) * 2))
  | i+1, j+1, c =>
    let d := c / (((i : ℂ) + 3) * (j + 3))
    ⟨i+1, j+1, d⟩ :: inverseTerm i j (d * ((i : ℂ) + 1) * (j + 1))

def invert (p : Pol) := p.flatMap fun a => inverseTerm a.i a.j a.c

structure Row where
  p : Pol
  a : Pol
  b : Pol

def conv (s : ℕ → Row) (v : Row → Pol) (n : ℕ) : Pol :=
  (List.range n).flatMap fun (i : ℕ) =>
    scale (((i : ℂ) + 1) / (n + 1)) (mul (s i).p (v (s (n-1-i))))

def input (s : ℕ → Row) : ℕ → Pol
  | 0 => source
  | n+1 => scale 2 (mul source (mul f (s n).a))

def rhs (s : ℕ → Row) (n : ℕ) := scale 4 (conv s Row.b n) ++ input s n

def row (s : ℕ → Row) (n : ℕ) : Row :=
  let p := invert (mul (rhs s n) disk)
  ⟨p, p ++ scale 2 (mul f (conv s Row.a n)), p ++ scale (-2) (mul f (conv s Row.b n))⟩

def approxP (s : ℕ → Row) (N : ℕ) (x y : ℂ) :=
  ∑ n ∈ Finset.range N, (1/2 : ℂ)^(n+1) * val (s n).p x y

def chart (s : ℕ → Row) :=
  (∀ n, s n = row s n) ∧
  (∀ x y, val f x y = (1 - x*y)^2 ∧ val source x y = q x * qStar y / 8) ∧
  (∀ n x y, let W := mul (s n).p f
    2 * val W x y - val f x y * mixed W x y = (val f x y)^2 * val (rhs s n) x y) ∧
  (∀ n z, star (val (s n).p z (star z)) = val (s n).p z (star z)) ∧
  (∀ n, mass (s n).p ≤ 1/32 ∧ mass (s n).a ≤ 1/32 ∧ mass (s n).b ≤ 1/32) ∧
  ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∃ P : ℂ,
    Tendsto (fun N => approxP s N x y) atTop (𝓝 P) ∧
    ∀ N, ‖P - approxP s N x y‖ ≤ (1/2 : ℝ)^N / 32

def curvBound :=
  ∀ (z : ℂ) (u : ℝ), ‖z‖ ≤ 1 → |u| ≤ 1/32 →
    Real.exp (2*u) * (1 - ‖z‖^2)^2 * ‖q z‖ / 4 ≤ 1/8

def orderAt (z : ℂ) (k : ℕ) := ∃ g : ℂ → ℂ, Continuous g ∧ g z ≠ 0 ∧
  ∀ x, q x = (x - z)^k * g x

def marks :=
  (∀ z, q z = 0 ↔ z = 0 ∨ z = 1/2 ∨ z = Complex.I/2) ∧
  orderAt 0 1 ∧ orderAt (1/2) 2 ∧ orderAt (Complex.I/2) 3

def rigid :=
  ∀ (a b : ℂ) (rev : Bool),
    let T := fun z : ℂ =>
      let v := if rev then star z else z
      a * (v - b) / (1 - star b * v)
    T 0 = 0 → T (1/2) = 1/2 → T (Complex.I/2) = Complex.I/2 →
    ∀ z, T z = z

def cylinder :=
  ∀ (d v e : ℝ → ℝ), d 0 = 1 → v 0 = 0 →
    (∀ t, HasDerivAt d (v t) t) → (∀ t, HasDerivAt v (d t + e t) t) →
    (∀ t, 0 ≤ t → 64 * e t ^ 2 ≤ d t ^ 2 + 3) →
    ∀ t h w Y Z : ℝ, 0 ≤ t → d t = h - 2*w → 1 ≤ h → Y^2 + Z^2 ≤ h^2 →
      1 ≤ d t ∧ 0 < 1/(h-w) ∧ 1/(h-w) ≤ 1 ∧ (Y/(h-w))^2 + (Z/(h-w))^2 ≤ 4

theorem main : (∃ s, chart s) ∧ curvBound ∧ marks ∧ rigid ∧ cylinder := by
  sorry

end

end OMA.S_mo_457971
