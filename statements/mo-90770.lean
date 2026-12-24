import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
Source: https://mathoverflow.net/questions/90770
Credit: @Kay0k1

For n = 1 mod 8, n > 1, take as input the exact sequence in the
question. G denotes the unstable group, t the tangent class, q the
stabilization. Compute the extension obstruction on EVERY lift of
the stable generator. In the nonsplit case every such lift generates
G, with double t. In the split case the whole group has exponent two.
Both behaviours occur with precisely these exactness data. This
isolates the missing topological input; it does not evaluate the
obstruction for a specific sphere.
-/

namespace OMA.S_mo_90770

variable {G : Type} [AddCommGroup G]

def Extension (t : G) (q : G → ZMod 2) : Prop :=
  t ≠ 0 ∧ t + t = 0 ∧ (∀ x y, q (x + y) = q x + q y) ∧
  (∀ x, q x = 0 ↔ x = 0 ∨ x = t) ∧ ∃ x, q x = 1

def Split (q : G → ZMod 2) : Prop :=
  ∃ s : ZMod 2 → G, (∀ a b, s (a + b) = s a + s b) ∧ ∀ a, q (s a) = a

theorem main :
    (∀ (A : Type) [AddCommGroup A] (t : A) (q : A → ZMod 2), Extension t q →
      (Split q ↔ ∀ x : A, x + x = 0) ∧
      (¬ Split q ↔ ∀ x, q x = 1 → x + x = t ∧
        ∀ y, y = 0 ∨ y = x ∨ y = x + x ∨ y = x + x + x)) ∧
    (∃ q : ZMod 4 → ZMod 2, Extension 2 q ∧ ¬ Split q) ∧
    Extension (0, 1) (Prod.fst : ZMod 2 × ZMod 2 → ZMod 2) ∧
    Split (Prod.fst : ZMod 2 × ZMod 2 → ZMod 2) := by
  sorry

end OMA.S_mo_90770
