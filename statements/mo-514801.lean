import Mathlib.Init

/-!
Both questions have negative answers. Affine version of C. Hacon's
example in the comments: take (A², {xy=0}) with both axes of coefficient
one. Compare identity with the blowup of their intersection.
Use the toric dictionary: a fan in the quadrant describes a birational
model; a subdivision covering it is proper, a strictly convex integral
support function gives projectivity. Check on lattice points, which
suffice by homogeneity and rational polyhedrality. Determinant one
gives smooth charts, with full toric boundary simple normal crossings.
Thus these are log resolutions (no requirement of being unchanged
over every snc point). The invariant log volume dlog x ∧ dlog y gives
canonical coefficient −1 on each ray. The transformed boundary has
the strict axes plus every exceptional divisor with coefficient one.
Hence K + boundary is actually zero, relatively nef, so each MMP stops
at once. Codimension-one equivalence over the base would preserve rays,
since primitive vectors give the valuations on the two characters.
We check the fan, projectivity, coefficient and valuation calculations.
-/
namespace OMA.S_mo_514801

abbrev V := Nat × Nat
def e : V := (1,0)
def f : V := (0,1)
def d : V := (1,1)
def original (a b : V) := a = e ∧ b = f
def blowup (a b : V) := (a = e ∧ b = d) ∨ (a = d ∧ b = f)
def inside (a b p : V) := ∃ i j : Nat,
  p.1 = i*a.1+j*b.1 ∧ p.2 = i*a.2+j*b.2
def ray (F : V → V → Prop) (p : V) := ∃ q, F q p ∨ F p q

open scoped Classical in
noncomputable def boundary (F : V → V → Prop) (p : V) : Int :=
  if p = e ∨ p = f then 1 else if ray F p then 1 else 0

def model (F : V → V → Prop) :=
  (∀ p, ∃ a b, F a b ∧ inside a b p) ∧
  (∀ a b, F a b → a.1*b.2 = 1+a.2*b.1) ∧
  (∃ H : V → Nat, ∀ a b, F a b → ∃ i j : Nat, ∀ p : V,
    i*p.1+j*p.2 ≤ H p ∧ (H p = i*p.1+j*p.2 ↔ inside a b p)) ∧
  ∀ p, ray F p → (-1 : Int) + boundary F p = 0

theorem main :
    model original ∧ model blowup ∧
    (∀ p, inside e d p → inside d f p → p.1 = p.2) ∧
    ray blowup d ∧ ¬ ray original d := by
  sorry

end OMA.S_mo_514801
