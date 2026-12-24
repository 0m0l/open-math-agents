import Mathlib

/-!
We work in the Weil parametrization given in the question, in arbitrary rank.
F is the function field, O the product of the completed local rings, A the
adeles. The two arrows are their usual inclusions. We prove the criterion
uniformly for any such diagram with the product formula. In particular it
does not depend on the constant field. Subbundles are over the given base.
The transition g takes integral coordinates to rational coordinates: the
lattice is g O^n. Thus a rational section 1 of the line glued by a has
local coordinates a⁻¹, and its divisor has degree -ordSum(a).
-/
namespace OMA.S_mo_228732
namespace Weil228732
open Matrix

structure Data (F O A : Type) [Field F] [CommRing O] [CommRing A] where
  rat : F →+* A
  int : O →+* A
  Point : Type
  residueDegree : Point → ℕ+
  /-- The finitely supported family of local orders of an idele.
  Values away from units are never used. -/
  divisor : A → Point →₀ ℤ
  mul : ∀ {x y}, IsUnit x → IsUnit y → divisor (x * y) = divisor x + divisor y
  principal : ∀ {x}, IsUnit x →
    (divisor (rat x)).sum (fun p z => (residueDegree p : ℤ) * z) = 0
  integralUnit : ∀ {x}, IsUnit x → divisor (int x) = 0

noncomputable def Data.ordSum {F O A : Type} [Field F] [CommRing O] [CommRing A]
    (D : Data F O A) (x : A) : ℤ :=
  (D.divisor x).sum fun p z => (D.residueDegree p : ℤ) * z

abbrev M (R : Type) (n k : ℕ) := Matrix (Fin n) (Fin k) R
abbrev Bundle (A : Type) [CommRing A] (n : ℕ) := (M A n n)ˣ

/-- A split short exact sequence in one chart. Only the injection and
projection must glue. The choices of splitting need not glue. -/
structure Frame (R : Type) [CommRing R] (n r s : ℕ) where
  i : M R n r
  p : M R s n
  t : M R r n
  j : M R n s
  ti : t * i = 1
  pi : p * i = 0
  tj : t * j = 0
  pj : p * j = 1
  total : i * t + j * p = 1

variable {F O A : Type} [Field F] [CommRing O] [CommRing A]
variable (D : Data F O A) {n r s : ℕ}

/-- Exact in the gluing category: split on the generic point and on the
formal discs, with both morphism squares commuting on the overlap. -/
def Extension (g : Bundle A n) (a : Bundle A r) (c : Bundle A s) : Prop :=
  ∃ (u : Frame F n r s) (v : Frame O n r s),
    g.val * v.i.map D.int = u.i.map D.rat * a.val ∧
    u.p.map D.rat * g.val = c.val * v.p.map D.int

/-- The double coset meets the block upper triangular locus with diagonal
a,c. The columns of [i j] are a basis, with inverse [t;p]. Writing the
change of basis without inverses avoids a choice of order on the sum. -/
def Block (g : Bundle A n) (a : Bundle A r) (c : Bundle A s) : Prop :=
  ∃ (u : Frame F n r s) (v : Frame O n r s) (b : M A r s),
    g.val * (fromCols v.i v.j).map D.int =
      (fromCols u.i u.j).map D.rat * fromBlocks a.val b 0 c.val

noncomputable def Order (g : Bundle A n) : ℤ := D.ordSum g.val.det

noncomputable def Slope (g : Bundle A n) : ℚ := -(Order D g : ℚ) / n

/-- Test all nonzero proper subbundles with locally free quotient. -/
def StableFor (strict : Bool) (g : Bundle A n) : Prop :=
  ∀ (r s : ℕ), 0 < r → 0 < s → n = r + s →
    ∀ (a : Bundle A r) (c : Bundle A s), Extension D g a c →
      if strict then Slope D a < Slope D g else Slope D a ≤ Slope D g

/-- Pure matrix test using positive orders of zeros. -/
def Test (strict : Bool) (g : Bundle A n) : Prop :=
  ∀ (r s : ℕ), 0 < r → 0 < s → n = r + s →
    ∀ (a : Bundle A r) (c : Bundle A s), Block D g a c →
      if strict then Order D c * r < Order D a * s else Order D c * r ≤ Order D a * s

/-- Successive factors, starting with the first subbundle and continuing
in its quotient. The list records (rank, degree) in filtration order. -/
def Chain (rel : ∀ {n r s}, Bundle A n → Bundle A r → Bundle A s → Prop)
    (ss : ∀ {n}, Bundle A n → Prop) :
    List (ℕ × ℤ) → ∀ {n}, Bundle A n → Prop
  | [], n, _ => n = 0
  | x :: xs, n, g => ∃ (r s : ℕ), 0 < r ∧ n = r + s ∧
      ∃ (a : Bundle A r) (c : Bundle A s), rel g a c ∧ ss a ∧
        x = (r, -Order D a) ∧ Chain rel ss xs c

def Decreasing (xs : List (ℕ × ℤ)) : Prop :=
  xs.Pairwise fun x y => (x.2 : ℚ) / x.1 > (y.2 : ℚ) / y.1

def HN (xs : List (ℕ × ℤ)) (g : Bundle A n) : Prop :=
  Decreasing xs ∧ Chain D (Extension D) (StableFor D false) xs g

def BlockHN (xs : List (ℕ × ℤ)) (g : Bundle A n) : Prop :=
  Decreasing xs ∧ Chain D (Block D) (Test D false) xs g

def SameClass (g h : Bundle A n) : Prop :=
  ∃ (l : Bundle F n) (k : Bundle O n),
    h.val * k.val.map D.int = l.val.map D.rat * g.val
end Weil228732

open Weil228732

theorem main : ∀ {F O A : Type} [Field F] [CommRing O] [CommRing A]
    (D : Data F O A) {n : ℕ} (g : Bundle A n),
    (∀ {r s} (a : Bundle A r) (c : Bundle A s), Extension D g a c ↔ Block D g a c) ∧
    (∀ {r s} (a : Bundle A r) (c : Bundle A s), n = r + s → Block D g a c →
      Order D g = Order D a + Order D c) ∧
    (∀ strict, StableFor D strict g ↔ Test D strict g) ∧
    (∀ xs, HN D xs g ↔ BlockHN D xs g) ∧
    (∀ h, SameClass D g h → Order D g = Order D h ∧
      (∀ strict, Test D strict g ↔ Test D strict h) ∧
      (∀ xs, BlockHN D xs g ↔ BlockHN D xs h)) := by sorry

end OMA.S_mo_228732
