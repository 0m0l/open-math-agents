import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Nat.Choose.Basic

/-!
# MO 363469. The shifted constant sheaf on a Segre cone

Use the standard computational criteria below, specialized to the family
of cones over P^a × P^b in its O(1,1) embedding (a,b positive).
The same two integers determine the variety, every coherent group used
in the depth test and the entire link calculation. There are no Betti
numbers, Gysin maps or local cohomology tables supplied as hypotheses.

The affine variety is the image of the outer product, i.e. the zero
locus of the two-rowed minors. Its punctured part is the complement of
the zero section in O(-1,-1); it is smooth, of dimension d=a+b+1.

For CM we use the section-ring criterion (Serre–Grothendieck):
H^q(O(t,t)) must vanish for every integer t and 0<q<a+b. Indeed, all
bidegree (t,t) monomials for t≥0 are products of bilinear monomials,
and negative twists have no sections, so the homogeneous coordinate ring
is the full section ring. The test below computes each Künneth summand
separately using the line bundle formula on projective space.

For middle perversity, smooth-locus conditions and support are automatic.
At the vertex the costalk in degree j is reduced H^(j+d-1) of the link
by the relative cone sequence. Thus the test is vanishing of positive
link cohomology in degrees ≤ d-2 (the circle bundle is connected).
The base has cohomology ℂ[x,y]/(x^(a+1), y^(b+1)) in even degrees,
x and y of degree two. The Gysin sequence gives even link cohomology
as the cokernel, odd as the kernel, of multiplication by x+y (the sign
of the Euler class is immaterial). We implement this multiplication
in the monomial basis, with out-of-box coefficients zero.
-/

namespace OMA.S_mo_363469

def cone (a b : ℕ) : Set (Fin (a+1) → Fin (b+1) → ℂ) :=
  Set.range fun z : (Fin (a+1) → ℂ) × (Fin (b+1) → ℂ) =>
    fun i j => z.1 i * z.2 j

def lineDim (r q : ℕ) (t : ℤ) : ℕ :=
  if q = 0 ∧ 0 ≤ t then (t.toNat + r).choose r
  else if q = r ∧ t < -(r : ℤ) then ((-t-1).toNat).choose r
  else 0

def sectionRingCM (a b : ℕ) : Prop :=
  ∀ (t : ℤ) (p q : ℕ), 0 < p + q → p + q < a + b →
    lineDim a p t * lineDim b q t = 0

def homogeneous (a b k : ℕ) (v : ℕ → ℕ → ℂ) : Prop :=
  ∀ i j, v i j ≠ 0 → i ≤ a ∧ j ≤ b ∧ i+j = k

noncomputable def eulerCup (a b : ℕ) (v : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  if i ≤ a ∧ j ≤ b then
    (if 0 < i then v (i-1) j else 0) + (if 0 < j then v i (j-1) else 0)
  else 0

def shiftedConstantPerverse (a b : ℕ) : Prop :=
  (∀ k : ℕ, 2*(k+1) + 1 < a+b+1 →
    ∀ v, homogeneous a b (k+1) v → ∃ u, homogeneous a b k u ∧ eulerCup a b u = v) ∧
  (∀ k : ℕ, (2*k+1) + 1 < a+b+1 →
    ∀ u, homogeneous a b k u → eulerCup a b u = 0 → u = 0)

theorem main : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ IsConnected (cone a b) ∧
    sectionRingCM a b ∧ ¬ shiftedConstantPerverse a b := by
  sorry

end OMA.S_mo_363469
