import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The entire first birth cohort in persistent H₁ of elliptic curve plots
Source: https://mathoverflow.net/questions/450221
Stephen McKean. Credit: @PianothShaveck

An answer to the request for information on loops as the prime or curve
varies. We use the Euclidean Vietoris-Rips filtration (diameter ≤ r),
with the integer representatives of the given affine equation, without
wrapping. See Marty's answer for the suggestion of first studying short
pairs on a torus. As Chris Wuthrich notes, the plot depends on the model.

We compute exactly the bars born at distance 1 for every prime and every
Weierstrass model. There is one [1,√2) per full unit square, at most two.
No assertion about bars born later. Here is the chain-level formulation.
Below 1 there are no edges. For 1 ≤ r < √2 the only possible edges in
the integer grid are the unit horizontal and vertical ones, and there
are no triangles. Hence H₁ is literally the kernel of the incidence map.
We give the unique coordinates of every such cycle over any additive
abelian coefficient group, and certify death by actual triangular
boundaries at √2. Over a field these coordinates give a basis.

h x y is oriented east from (x-1,y), v x y south from (x,y) to (x,y-1).
Indices zero on a missing side have zero coefficient. Squares are indexed
by their upper right corner. The support conditions make all chains finite.
-/
namespace OMA.S_mo_450221

variable {p : ℕ} (E : WeierstrassCurve.Affine (ZMod p))

def Dot (x y : ℕ) : Prop := x < p ∧ y < p ∧ E.Equation x y

def Square (x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ Dot E (x-1) (y-1) ∧ Dot E x (y-1) ∧ Dot E (x-1) y ∧ Dot E x y

abbrev Grid (R : Type) := ℕ → ℕ → R

variable {R : Type} [AddCommGroup R]

def Cycle (h v : Grid R) : Prop :=
  (∀ x y, h x y ≠ 0 → 0 < x ∧ Dot E (x-1) y ∧ Dot E x y) ∧
  (∀ x y, v x y ≠ 0 → 0 < y ∧ Dot E x (y-1) ∧ Dot E x y) ∧
  ∀ x y, h (x+1) y - h x y = v x (y+1) - v x y

def Supported (w : Grid R) : Prop := ∀ x y, w x y ≠ 0 → Square E x y

def east (w : Grid R) : Grid R := fun x y => w x (y+1) - w x y
def south (w : Grid R) : Grid R := fun x y => w (x+1) y - w x y

/-- Two types of oriented triangles along the SW-NE diagonal. The three
boundary equations give the prescribed horizontal, vertical and zero
diagonal coefficients respectively. Each allowed triangle has diameter √2. -/
def Filled (h v : Grid R) : Prop :=
  ∃ a b : Grid R,
    (∀ x y, a x y ≠ 0 → 0 < x ∧ 0 < y ∧ Dot E (x-1) (y-1) ∧ Dot E x (y-1) ∧ Dot E x y) ∧
    (∀ x y, b x y ≠ 0 → 0 < x ∧ 0 < y ∧ Dot E (x-1) (y-1) ∧ Dot E (x-1) y ∧ Dot E x y) ∧
    (∀ x y, h x y = a x (y+1) - b x y) ∧
    (∀ x y, v x y = b (x+1) y - a x y) ∧
    (∀ x y, b x y - a x y = 0)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve.Affine (ZMod p)) [E.IsElliptic],
    (∃ i j : ℕ × ℕ, ∀ x y, Square E x y → (x,y) = i ∨ (x,y) = j) ∧
    ∀ (R : Type) [AddCommGroup R],
      (∀ w : Grid R, Supported E w → Cycle E (east w) (south w)) ∧
      ∀ h v : Grid R, Cycle E h v →
        (∃! w : Grid R, Supported E w ∧ east w = h ∧ south w = v) ∧ Filled E h v := by
  sorry

end OMA.S_mo_450221
