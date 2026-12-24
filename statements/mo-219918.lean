import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Tautological pullback for a blow-up, including all exterior powers

Source: https://mathoverflow.net/questions/219918 (Higgs-Boson).
Credit: @Cameron-Lyons (Codex)

Write f : Y → X for the blow-up of a smooth center Z of codimension
c ≥ 2 in a projective manifold of dimension d, E for the exceptional
divisor, and p for the projection of the source projective bundle.
Let H_X and H_Y be the respective hyperplane classes. The difference
in Picard groups, in the order asked, depends on convention.

* If P parametrizes lines, the map is literally induced by df,
  as in the question. Then the difference is ZERO.
* If P parametrizes one-dimensional quotients, transport the quotient
  over the isomorphism locus by the inverse of df. Then the difference
  is +p*E. The morphism of vector bundles df itself acts on quotients
  in the reverse direction.

The pullback here is the class on the source, equivalently the pullback
over the domain of the rational map extended across codimension two.
On a resolved graph one must also keep track of the exceptional class
over the base locus. For related work with the quotient convention see
the elementary transformation of Maruyama as used by Kim, Kim and Lee,
https://arxiv.org/abs/2408.14411, just before Lemma 2.6. That calculation
on a modification is useful for comparison. We give the direct line
answer, both signs in every codimension and a general weight formula.

## Differential and base loci

Use smooth coordinates with center given by the first c coordinates
vanishing. On the chart for the first normal direction, the map is

  (t,u,z) ↦ (t,tu,z),       E = {t=0}.

Here u has length b=c-1 and z has length d-c. Differentiating over
the dual numbers sends (a,v,w) to (a,ua+tv,w). Subtract u times the
first coordinate from the middle ones in the target. Thus in regular
frames df has d-b diagonal entries 1, followed by b entries t.
The covector map, multiplied by t to cancel the simple pole, sends
(α,β,γ) to (tα-u·β,β,tγ). Its pairing with the image of a vector
is t times the old pairing. Under the dual frame change the entries
are t in the unscaled directions and 1 in the scaled ones.

Over E the lines in the kernel of df have codimension d-b inside
each projective fiber. The zeros of the normalized covector map
have fiber codimension b. The two base loci therefore have total
codimension d-c+2 and c, respectively. Both are at least two.

For lines, df identifies the tautological subline with the target
subline wherever it has nonzero image. For quotients, use lines
in the dual bundle. The inverse transpose is a map to the target
dual twisted by O(E). The source subline therefore equals the
pulled-back target subline tensored by O(p*E) on this open set.
Dualizing and solving for the target hyperplane gives exactly the
positive sign above. Since the source is smooth, restriction of
Picard groups across a subset of codimension ≥ 2 is an isomorphism.

For clarity, write F for the exceptional divisor of the blow-up
of the base ideal on the source and r for that blow-up map. On this
resolution, in the lines case the target class pulls back to
r*H_Y-F, and in the quotient case to r*(H_Y+p*E)-F. Indeed the
coordinates of the normalized map generate the base ideal locally.
On a chart where a kernel coordinate is nonzero, the ideal is generated
by t and the unscaled output coordinates. Factoring off this ideal
on the blow-up leaves a nowhere vanishing vector, giving the correction
-F. Pushing down kills F. This also explains why the formulas on a
graph should not be read as identities on the original bundle.

## Divisor calculation checked below

Take Δ to be all prime divisors of the source projective bundle and
F its rational function field. The order map sends a nonzero function
to its vector of orders. To represent a rational generator of the
tautological subline at a prime P, write its vector x in a regular
frame. The coordinates are nonzero in F since the point is the
generic fiber line and the frames can be taken from the base.
The order of its dual generator is

  -min_i ord_P(x_i).

Indeed multiplying x by a scalar makes it integral just when the
scalar has order at least this threshold. At equality some coordinate
is a unit. Lean verifies the threshold, independence of integral
frame, and invariance modulo principal divisors under changing the
rational generator. The use of all integer-valued functions on Δ
for the ambient group is harmless: the divisors in this application
are finitely supported, and two such vectors differ by a principal
divisor in this group exactly when they do in the divisor group.

Outside the vertical exceptional primes the differential is invertible,
and we use matching frames. At a vertical exceptional prime a rational
generator at the generic point of a projective fiber has all coordinates
of equal order in frames pulled up from the base. Indeed after choosing
one coordinate as unit, the remaining ratios reduce to nonzero rational
functions on the projective space over the residue field. This gives
the disjunction in Adapted, with no condition needed on horizontal
primes when the elementary orders agree.

If the diagonal entries have orders a_i, the difference of hyperplane
classes thus has coefficient -min a_i for lines. On dualizing the
inverse the coefficient is max a_i. The first assertion of main
applies this to b(P)=c-1 over E and zero elsewhere, with t a local
equation of p*E, and returns exactly the two classes in the question.
It allows the codimensions to vary between components.

## A general formula

Replace the tangent bundles by the same Schur functor of them.
Use column heights h_j in nonincreasing order, each at most d.
In a semistandard tableau basis the elementary order is the sum of
the orders in the boxes with their indicated letters. This is the
standard tableau basis theorem, for example Theorem 6.2.3 in
https://mathweb.ucsd.edu/~ssam/old/22W-202B/notes.pdf .
Indeed diagonal scaling multiplies the pure tensor by the product
of its entries, unchanged by the Young symmetrizer.

For any nondecreasing list of elementary orders, the least possible
sum uses the first h_j letters in each column and the greatest uses
the last h_j letters. Both fillings have weakly increasing rows.
Strict increase in a column bounds every entry between the corresponding
two extremes. This argument also works with arbitrary elementary
divisors in a Smith form over a discrete valuation ring.

For a blow-up, the resulting coefficients of p*E are therefore

  lines       -∑_j max(0,h_j-(d-b)),
  quotients   +∑_j min(h_j,b).

In particular for the r-th exterior power there is just one column
of height r. The top exterior power gives opposite corrections of
magnitude c-1, as also follows from the canonical class formula.

The smooth coordinates, divisor interpretation and standard tableau
basis theorem are explained here. Lean checks the differential in
these charts, the two frame changes and kernels, the order and class
formulas and the extremal tableaux for every permitted shape.
-/

namespace OMA.S_mo_219918
noncomputable section
open scoped Classical

/-- In a standard blow-up chart the center has codimension b+1 and dimension z. -/
abbrev Coordinates (R : Type) (b z : ℕ) := R × (Fin b → R) × (Fin z → R)

def blow {R : Type} [CommRing R] {b z : ℕ} (x : Coordinates R b z) :
    Coordinates R b z :=
  (x.1,fun i => x.1*x.2.1 i,x.2.2)

def jet {R : Type} {b z : ℕ} (x v : Coordinates R b z) :
    Coordinates (DualNumber R) b z :=
  ((x.1,v.1),fun i => (x.2.1 i,v.2.1 i),fun j => (x.2.2 j,v.2.2 j))

def tangent {R : Type} [CommRing R] {b z : ℕ} (x v : Coordinates R b z) :
    Coordinates R b z :=
  (v.1,fun i => x.2.1 i*v.1 + x.1*v.2.1 i,v.2.2)

/-- The inverse transpose times the local equation of the exceptional divisor. -/
def scaledCovector {R : Type} [CommRing R] {b z : ℕ} (x α : Coordinates R b z) :
    Coordinates R b z :=
  (x.1*α.1 - ∑ i, x.2.1 i * α.2.1 i, α.2.1, fun j => x.1 * α.2.2 j)

def pairing {R : Type} [CommRing R] {b z : ℕ} (α v : Coordinates R b z) : R :=
  α.1*v.1 + (∑ i, α.2.1 i * v.2.1 i) + ∑ j, α.2.2 j * v.2.2 j

/-- Orders of invertible elements of the function field at prime divisors. -/
abbrev DivMap (F Δ : Type) [Field F] := Additive Fˣ →+ (Δ → ℤ)

def ord {F Δ : Type} [Field F] (v : DivMap F Δ) (P : Δ) (x : Fˣ) : ℤ :=
  v (Additive.ofMul x) P

/-- The local order of the hyperplane sheaf in rational homogeneous
    coordinates. Only nonzero rational coordinates are needed. -/
def hyperplane {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (x : Δ → I → Fˣ) : Δ → ℤ :=
  fun P => -(Finset.univ.inf' Finset.univ_nonempty (fun i => ord v P (x P i)))

def divisorClass {F Δ : Type} [Field F] (v : DivMap F Δ) :=
  QuotientAddGroup.mk' v.range

/-- At a vertical prime use a generic fiber point in a frame from the base.
    No condition on coordinates at primes where all elementary orders agree. -/
def Adapted {F Δ I : Type} [Field F] (v : DivMap F Δ) (a x : Δ → I → Fˣ) : Prop :=
  ∀ P, (∀ i j, ord v P (a P i) = ord v P (a P j)) ∨
    (∀ i j, ord v P (x P i) = ord v P (x P j))

/-- Number b(P) of scaled directions at P. A horizontal prime or a
    prime away from the exceptional divisor has b(P) = 0. -/
def exceptional {Δ : Type} (b : Δ → ℕ) : Δ → ℤ :=
  fun P => if b P = 0 then 0 else 1

def elementary {d : ℕ} (b : ℕ) (i : Fin d) : ℤ := if i.val < d-b then 0 else 1

def diag {F Δ : Type} [Field F] (d : ℕ) (t : Δ → Fˣ) (b : Δ → ℕ) :
    Δ → Fin d → Fˣ :=
  fun P i => t P ^ elementary (b P) i

/-- Column heights are weakly decreasing. Columns are strict, rows weak. -/
abbrev Tableaux {k : ℕ} (d : ℕ) (h : Fin k → ℕ) :=
  {T : ∀ j, Fin (h j) → Fin d //
    (∀ j, StrictMono (T j)) ∧
    ∀ j l, j ≤ l → ∀ (r : Fin (h j)) (s : Fin (h l)), r.val = s.val → T j r ≤ T l s}

def weight {k d : ℕ} {h : Fin k → ℕ} (a : Fin d → ℤ) (T : Tableaux d h) : ℤ :=
  ∑ j, ∑ i, a (T.val j i)

/-- Total forced entries in the last b letters, and maximum possible total. -/
def minBoxes {k : ℕ} (d : ℕ) (h : Fin k → ℕ) (b : ℕ) : ℤ :=
  ∑ j, ((h j - (d-b) : ℕ) : ℤ)

def maxBoxes {k : ℕ} (h : Fin k → ℕ) (b : ℕ) : ℤ :=
  ∑ j, (min (h j) b : ℕ)

def lowTable {d k : ℕ} {h : Fin k → ℕ} (hd : ∀ j, h j ≤ d) : Tableaux d h := by
  refine ⟨fun j => Fin.castLE (hd j),fun _ => Fin.strictMono_castLE _,?_⟩
  intro j l _ r s hrs
  exact Fin.le_def.mpr hrs.le

def highTable {d k : ℕ} {h : Fin k → ℕ} (hd : ∀ j, h j ≤ d) (hh : Antitone h) :
    Tableaux d h := by
  refine ⟨fun j r => ⟨d - h j + r.val,by have := hd j; omega⟩,?_,?_⟩
  · intro j r s hrs
    apply Fin.lt_def.mpr
    dsimp
    omega
  · intro j l hj r s hrs
    have hle := hh hj
    apply Fin.le_def.mpr
    dsimp
    omega

/-- The diagonal matrix on a tableau basis, before passing to orders. -/
def schur {F Δ : Type} [Field F] {d k : ℕ}
    (h : Fin k → ℕ) (a : Δ → Fin d → Fˣ) : Δ → Tableaux d h → Fˣ :=
  fun P T => ∏ j, ∏ i, a P (T.val j i)

def schurDiv {F Δ : Type} [Field F] {d k : ℕ} {h : Fin k → ℕ}
    (hd : ∀ j, h j ≤ d) (v : DivMap F Δ) (x : Δ → Tableaux d h → Fˣ) : Δ → ℤ :=
  let _ : Nonempty (Tableaux d h) := ⟨lowTable hd⟩
  hyperplane v x

/-- The two triangular target frame changes for the vector and its dual. -/
def shear {R : Type} [CommRing R] {b z : ℕ} (u : Fin b → R) (v : Coordinates R b z) :
    Coordinates R b z := (v.1,fun i => v.2.1 i - u i*v.1,v.2.2)

def dualShear {R : Type} [CommRing R] {b z : ℕ} (u : Fin b → R) (α : Coordinates R b z) :
    Coordinates R b z := (α.1 + ∑ i, u i * α.2.1 i, α.2.1,α.2.2)

theorem main :
    (∀ {F Δ : Type} [Field F] {d : ℕ} [NeZero d]
    (v : DivMap F Δ) (t : Δ → Fˣ) (b : Δ → ℕ)
    (_h : ∀ P, ord v P (t P) = exceptional b P) (_hd : ∀ P, b P < d)
    (x y : Δ → Fin d → Fˣ) (_hx : Adapted v (diag d t b) x) (_hy : Adapted v (diag d t b) y),
    divisorClass v (hyperplane v (diag d t b * x)) = divisorClass v (hyperplane v x) ∧
    divisorClass v (hyperplane v ((diag d t b)⁻¹ * y)) =
      divisorClass v (hyperplane v y) + divisorClass v (exceptional b)) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (x v : Coordinates R b z),
    blow (jet x v) = jet (blow x) (tangent x v)) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (x α v : Coordinates R b z),
    pairing (scaledCovector x α) (tangent x v) = x.1 * pairing α v) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (x v α : Coordinates R b z),
    shear (-x.2.1) (shear x.2.1 v) = v ∧ dualShear (-x.2.1) (dualShear x.2.1 α) = α ∧
    shear x.2.1 (tangent x v) = (v.1,fun i => x.1*v.2.1 i,v.2.2) ∧
    dualShear x.2.1 (scaledCovector x α) = (x.1*α.1,α.2.1,fun i => x.1*α.2.2 i)) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (u : Fin b → R) (v α : Coordinates R b z),
    pairing (dualShear u α) (shear u v) = pairing α v) ∧
    (∀ {R : Type} [CommRing R] {b z : ℕ} (x : Coordinates R b z)
    (_h : x.1 = 0) (v α : Coordinates R b z),
    (tangent x v = 0 ↔ v.1 = 0 ∧ v.2.2 = 0) ∧
    (scaledCovector x α = 0 ↔ α.2.1 = 0)) ∧
    (∀ {F I Δ : Type} [Field F] [Fintype I] [Nonempty I]
    (v : DivMap F Δ) (P : Δ) (O : Subring F)
    (_hO : ∀ c : Fˣ, (c : F) ∈ O ↔ 0 ≤ ord v P c) (x : Δ → I → Fˣ) (c : Fˣ),
    (∀ i, (c : F) * ↑(x P i) ∈ O) ↔ hyperplane v x P ≤ ord v P c) ∧
    (∀ {F I Δ : Type} [Field F] [Fintype I] [Nonempty I]
    (v : DivMap F Δ) (P : Δ) (O : Subring F)
    (_hO : ∀ c : Fˣ, (c : F) ∈ O ↔ 0 ≤ ord v P c)
    (x y : Δ → I → Fˣ) (A B : I → I → O)
    (_ha : ∀ i, (y P i : F) = ∑ j, (A i j : F) * ↑(x P j))
    (_hb : ∀ i, (x P i : F) = ∑ j, (B i j : F) * ↑(y P j)),
    hyperplane v x P = hyperplane v y P) ∧
    (∀ {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (x : Δ → I → Fˣ) (c : Fˣ),
    divisorClass v (hyperplane v (fun P i => c*x P i)) = divisorClass v (hyperplane v x)) ∧
    (∀ {F Δ I : Type} [Field F] [Fintype I] [Nonempty I] (v : DivMap F Δ)
    (a x y : Δ → I → Fˣ) (_hx : Adapted v a x) (_hy : Adapted v a y)
    (lo hi : Δ → ℤ) (_hl : ∀ P, IsLeast (Set.range fun i => ord v P (a P i)) (lo P))
    (_hh : ∀ P, IsGreatest (Set.range fun i => ord v P (a P i)) (hi P)),
    divisorClass v (hyperplane v (a*x)) - divisorClass v (hyperplane v x) =
      -divisorClass v lo ∧
    divisorClass v (hyperplane v (a⁻¹*y)) - divisorClass v (hyperplane v y) =
      divisorClass v hi) ∧
    (∀ {F Δ : Type} [Field F] {d k : ℕ} (h : Fin k → ℕ)
    (v : DivMap F Δ) (a : Δ → Fin d → Fˣ) (P : Δ) (T : Tableaux d h),
    ord v P (schur h a P T) = weight (fun i => ord v P (a P i)) T) ∧
    (∀ {k d : ℕ} {h : Fin k → ℕ} (hd : ∀ j, h j ≤ d)
    (hh : Antitone h) (a : Fin d → ℤ) (_ha : Monotone a),
    IsLeast (Set.range (weight (h := h) a)) (weight a (lowTable hd)) ∧
    IsGreatest (Set.range (weight (h := h) a)) (weight a (highTable hd hh))) ∧
    (∀ {F Δ : Type} [Field F] {d k : ℕ} {h : Fin k → ℕ}
    (hd : ∀ j, h j ≤ d) (_hh : Antitone h) (v : DivMap F Δ)
    (t : Δ → Fˣ) (b : Δ → ℕ) (_ht : ∀ P, ord v P (t P) = exceptional b P)
    (x y : Δ → Tableaux d h → Fˣ)
    (_hx : Adapted v (schur h (diag d t b)) x) (_hy : Adapted v (schur h (diag d t b)) y),
    divisorClass v (schurDiv hd v (schur h (diag d t b)*x)) - divisorClass v (schurDiv hd v x) =
      -divisorClass v (fun P => minBoxes d h (b P)) ∧
    divisorClass v (schurDiv hd v ((schur h (diag d t b))⁻¹*y)) - divisorClass v (schurDiv hd v y) =
      divisorClass v (fun P => maxBoxes h (b P))) ∧
    (∀ (d b r : ℕ),
    minBoxes d (fun _ : Fin 1 => r) b = ((r-(d-b) : ℕ) : ℤ) ∧
    maxBoxes (fun _ : Fin 1 => r) b = (min r b : ℕ)) := by
  sorry

end
end OMA.S_mo_219918
