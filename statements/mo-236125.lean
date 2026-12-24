import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Action.Defs

/-!
An obstruction test for the tower question, including the lim¹ issue
requested in the author's comment. Work in degrees n ≥ 2 with nilpotent
spaces and nilpotent limit components, and suppose the levelwise
rational homotopy groups are finite-dimensional. This includes the
eventually constant rational tower in the question. Degree one and
components need separate checks when not simply connected.

Write A_i = π_n X_i, Q_i = A_i ⊗ ℚ with their bonding maps, and
G = π_n holim X_i. The integral Milnor sequence supplies a surjection
from G to compatible A-families with kernel D = lim¹ π_{n+1} X_i.
The rational tower has zero lim¹ by Mittag-Leffler (descending chains
of subspaces at a fixed stage stabilize). Thus π_n of the other limit
is the group of compatible Q-families. Its comparison from G is
coordinatewise rationalization after projection.

An integral map into a rational vector space induces an isomorphism
after tensoring with ℚ exactly when its kernel and cokernel are torsion.
We compute this test on G in terms of the tower alone:
(1) D is torsion;
(2) a compatible integral family of torsion classes has a common
    annihilator, allowed to depend on the family;
(3) a compatible rational family admits a compatible integral lift
    after clearing ONE denominator across the tower.
These conditions in all degrees decide the simply connected case by
Whitehead. Even for towers of projections of finite products of
K(ℤ,2)'s, (3) can fail: take successive initial segments of 1,1/2,
1/3,... . The last assertion checks the denominator obstruction.

The two standard homotopy inputs are used as described above. The
proof does not assume localization commutes with either derived limit.
-/
namespace OMA.S_mo_236125

def coherent {A : ℕ → Type} [∀ i, AddCommGroup (A i)] (t : ∀ i, A (i+1) →+ A i) (a : ∀ i, A i) :=
  ∀ i, t i (a (i+1)) = a i

theorem main :
    ∀ {A Q : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (Q i)]
      {G D : Type} [AddCommGroup G] [AddCommGroup D]
      (t : ∀ i, A (i+1) →+ A i) (u : ∀ i, Q (i+1) →+ Q i)
      (r : ∀ i, A i →+ Q i) (p : ∀ i, G →+ A i) (j : D →+ G),
    Function.Injective j →
    (∀ g, (∀ i, p i g = 0) ↔ ∃ d, j d = g) →
    (∀ a, coherent t a ↔ ∃ g, ∀ i, p i g = a i) →
    (∀ i x, r i x = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0) →
    (((∀ g, (∀ i, r i (p i g) = 0) → ∃ n : ℕ, 0 < n ∧ n • g = 0) ∧
      (∀ q, coherent u q → ∃ (n : ℕ) (g : G), 0 < n ∧ ∀ i, r i (p i g) = n • q i)) ↔
     ((∀ d : D, ∃ n : ℕ, 0 < n ∧ n • d = 0) ∧
      (∀ a, coherent t a → (∀ i, ∃ n : ℕ, 0 < n ∧ n • a i = 0) →
        ∃ n : ℕ, 0 < n ∧ ∀ i, n • a i = 0) ∧
      (∀ q, coherent u q → ∃ (n : ℕ) (a : ∀ i, A i), 0 < n ∧ coherent t a ∧
        ∀ i, r i (a i) = n • q i))) ∧
    (¬ ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, (k+1) ∣ n) := by
  sorry

end OMA.S_mo_236125
