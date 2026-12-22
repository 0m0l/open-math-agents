import Mathlib

/-!
# The restricted logarithmic de Rham complex (MathOverflow 478117)

Use the comparison hypotheses in the edit: the logarithmic extension K
and K(-Z) compute the ordinary and compactly supported extensions,
with the comparison map represented by the inclusion. By the displayed
localization triangle, compute its cone. The answer on Z is the termwise
restriction of K, with its induced differential. This uses the whole
logarithmic complex, including tangential forms.

Here is the stalkwise quasi-isomorphism calculation, valid at every point
and every degree n. A,B,C,D are K in degrees n-1 through n+2. The maps t
are multiplication by a local equation of the smooth Cartier divisor,
injective on these locally free terms. The operators l are exterior
multiplication by dlog t. The relation d(tu)=t(du+l u) gives the twisted
differential. There is no assumption that d is linear over functions.

The canonical cone projection sends (x,y) to x modulo tB. We check that
the twisted maps square to zero and that the restricted differential is
well-defined, lift every restricted cocycle, and identify equality modulo
boundaries in both directions. These checks give a quasi-isomorphism on
all stalks. Projection modulo the divisor ideal is canonical independently
of the local equation, so the map is global.
-/

namespace OMA.S_mo_478117

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

def coneCycle (d : B →+ C) (e : C →+ D) (t : C →+ C) (x : B) (y : C) : Prop :=
  d x + t y = 0 ∧ e y = 0

def coneBoundary (d : A →+ B) (e : B →+ C) (t : B →+ B) (x : B) (y : C) : Prop :=
  ∃ a b, x = d a + t b ∧ y = -e b

theorem main : ∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    (f : A →+ B) (g : B →+ C) (h : C →+ D)
    (tA : A →+ A) (tB : B →+ B) (tC : C →+ C) (tD : D →+ D)
    (lA : A →+ B) (lB : B →+ C) (lC : C →+ D),
    Function.Injective tC → Function.Injective tD →
    (∀ a, g (f a) = 0) → (∀ b, h (g b) = 0) →
    (∀ a, f (tA a) = tB (f a + lA a)) →
    (∀ b, g (tB b) = tC (g b + lB b)) →
    (∀ c, h (tC c) = tD (h c + lC c)) →
    (∀ a, (g + lB) ((f + lA) a) = 0) ∧
    (∀ b, (h + lC) ((g + lB) b) = 0) ∧
    (∀ a, f (tA a) ∈ tB.range) ∧ (∀ b, g (tB b) ∈ tC.range) ∧
    (∀ x, g x ∈ tC.range ↔ ∃! y, coneCycle g (h + lC) tC x y) ∧
    (∀ x y, coneCycle g (h + lC) tC x y →
      (coneBoundary f (g + lB) tB x y ↔ ∃ a, x - f a ∈ tB.range)) ∧
    (∀ x y x' y', coneCycle g (h + lC) tC x y → coneCycle g (h + lC) tC x' y' →
      (coneBoundary f (g + lB) tB (x-x') (y-y') ↔
        ∃ a, x - x' - f a ∈ tB.range)) := by
  sorry

end OMA.S_mo_478117
