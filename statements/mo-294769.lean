import Mathlib.Init
/-!
Work on the universal smooth proper curve over a fine level cover of
M_g. Write S for its total space (pointed curves), M for M_g, and
f : S → M for forgetting both marking and level, a proper map.
Over S take the pullback curve C ×_B C → C. Its diagonal is a
relative Cartier divisor. Use the following standard geometric inputs:
* deg K = 2g−2 and principal divisors have degree zero on each fibre,
* relative canonical and diagonal are line bundles, as are their tensor
  powers (including duals),
* cohomological upper semicontinuity for a line bundle in a proper
  flat family, and closedness of proper images.

Divisors are integer orders at all points. The predicate family means
that their associated bundles extend to one line bundle on the total
space of the pullback family. No continuously varying rational
trivializations are required. Sections are computed via rational
functions, so nonzero sections mean effectivity after adding a principal
divisor. The proof constructs the family of tests and proves the
equivalence with rational linear equivalence using actual orders. It
does not require a relative Abel map or any torsion-locus hypothesis.
-/
namespace OMA.S_mo_294769
def total {P : Type} (D : P → Int) : List P → Int
  | [] => 0
  | x :: xs => D x + total D xs

structure Fibre (g : Int) where
  P : Type
  K : P → Int
  mark : P
  principal : (P → Int) → Prop
  pt : P → Int
  ptMark : pt mark = 1
  ptOther : ∀ q, q ≠ mark → pt q = 0
  degrees : ∀ F, principal F → ∀ p : P, ∃ l : List P, p ∈ l ∧
    total K l = 2*g-2 ∧ total F l = 0 ∧
    total pt l = 1

variable {g : Int} {S : Type} (C : S → Fibre g)
abbrev Divs := (s : S) → (C s).P → Int
def sectionExists (A : Divs C) (s : S) :=
  ∃ F, (C s).principal F ∧ ∀ p, 0 ≤ A s p + F p
def image {M : Type} (f : S → M) (T : S → Prop) (x : M) :=
  ∃ s, f s = x ∧ T s

theorem main : ∀ {g : Int} {S M : Type} (C : S → Fibre g) (f : S → M)
    (point : Divs C) (family : Divs C → Prop)
    (closedS : (S → Prop) → Prop) (closedM : (M → Prop) → Prop),
    (∀ s, point s (C s).mark = 1 ∧ ∀ p, p ≠ (C s).mark → point s p = 0) →
    family (fun s => (C s).K) → family point →
    (∀ A B, family A → family B → ∀ a b : Int,
      family (fun s p => a*A s p + b*B s p)) →
    (∀ A, family A → closedS (sectionExists C A)) →
    (∀ T, closedS T → closedM (image f T)) →
    ∃ W : Nat → M → Prop, (∀ n, closedM (W n)) ∧
      ∀ x, (∃ n, W n x) ↔
        ∃ s, f s = x ∧ ∃ n : Nat, ∃ F, (C s).principal F ∧
          ∀ p, ((n:Int)+1) * ((C s).K p - (2*g-2)*point s p) = -F p := by
  sorry
end OMA.S_mo_294769
