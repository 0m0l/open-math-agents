import Mathlib

/-!
Source: https://mathoverflow.net/questions/338867

For the fundamental discriminant −23, the trivial subgroup of the proper
form class group has index three. Count positive integers represented by a
class, counting each integer only once across all classes. For every cutoff
there is a later cutoff at which the principal class alone represents more
than two fifths of the represented integers. In particular the proposed
proportion fails already on initial intervals. There are also arbitrarily
far-out intervals of five consecutive integers on which at least three
fifths of the represented integers are represented by the principal class.
-/

namespace OMA.S_mo_338867

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ

def Form.eval (f : Form) (x y : ℤ) : ℤ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

def valid (f : Form) : Prop :=
  0 < f.a ∧ f.b ^ 2 - 4 * f.a * f.c = -23

/-- Proper equivalence uses integral substitutions of determinant one. -/
def properEq (f g : Form) : Prop :=
  ∃ p q r s : ℤ, p * s - q * r = 1 ∧
    ∀ x y, f.eval (p * x + q * y) (r * x + s * y) = g.eval x y

def P : Form := ⟨1, 1, 6⟩
def Q : Form := ⟨2, 1, 3⟩
def Qrev : Form := ⟨2, -1, 3⟩

def representative (f : Form) : Prop := f = P ∨ f = Q ∨ f = Qrev

def represents (f : Form) (n : ℕ) : Prop :=
  ∃ x y : ℤ, f.eval x y = (n : ℤ)

def represented (n : ℕ) : Prop :=
  ∃ f : Form, valid f ∧ represents f n

noncomputable def windowCount (S : ℕ → Prop) (a b : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc a b).filter S).card

noncomputable def count (S : ℕ → Prop) (n : ℕ) : ℕ :=
  windowCount S 1 n

noncomputable def proportion (n : ℕ) : ℝ :=
  (count (represents P) n : ℝ) / count represented n

/-- The three representatives determine the index, and the proposed limit
fails for the principal class even on the full initial interval. -/
theorem main :
    (Nat.Prime 23 ∧ (-23 : ℤ) % 4 = 1) ∧
    (∀ g : Form, representative g → valid g) ∧
    (∀ f : Form, valid f → ∃! g : Form, representative g ∧ properEq f g) ∧
    (∀ cutoff : ℕ, ∃ n ≥ cutoff, 2 * count represented n < 5 * count (represents P) n) ∧
    (¬ Filter.Tendsto proportion Filter.atTop (nhds (1 / 3 : ℝ))) ∧
    (∀ cutoff : ℕ, ∃ a ≥ cutoff, 0 < a ∧
      3 ≤ windowCount (represents P) a (a+4) ∧
      windowCount (represents P) a (a+4) ≤ windowCount represented a (a+4) ∧
      3 * windowCount represented a (a+4) ≤ 5 * windowCount (represents P) a (a+4)) := by
  sorry

end OMA.S_mo_338867
