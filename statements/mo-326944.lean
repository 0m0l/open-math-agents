import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# A perfect Morse function with an unavoidable third product (MO 326944)

The general assertion is false. Work over the reals on the circle bundle
of Euler number ±1 over the two-torus, the compact Heisenberg manifold.
Here is an explicit fixed function, including the geometric chart convention
used in the computation below. Write c,s for cosine and sine, and put
h = 2 - c(x) - c(y). Away from the unique zero of h use the trivial bundle
and function √h c(t). Near the zero use oriented coordinates
u = √2 sin(x/2), v = √2 sin(y/2), so h = u² + v². Glue by
t = t' + arg(u + iv). This transition has winding one. The function in the
second chart is u c(t') - v s(t'), so is smooth across the central fibre.
A point is recorded by x,y,t away from that fibre and by x,y,t' on it.

The angular derivatives away from the centre, multiplied respectively by
2√h, 2√h and 1/√h, are s(x)c(t), s(y)c(t), -s(t). At a zero of those
derivatives the Hessian is diagonal; after the same positive rescalings
its entries are c(x)c(t), c(y)c(t), -c(t). On the central fibre the
two horizontal derivatives are c(t'), -s(t'). The theorem checks the
critical locus, nondegeneracy, and counts by index, then uses the Morse
rank identities to show that the differential has rank zero.

The standard geometric inputs for the obstruction are Nomizu's model
Λ(x,y,z), dx = dy = 0, dz = xy (hence Betti numbers 1,2,2,1),
and the Morse A-infinity comparison with forms for regular choices of
gradient tree perturbations. A minimal Morse model therefore admits
an A-infinity quasi-isomorphism to this invariant model. We spell out
only the needed components: on degree-one inputs f and g are the linear
term in degrees one and two, U and W are the higher comparison terms,
with signs absorbed in their conventions. The arity-three identity is
needed only on pairs with zero product. No nonzero Massey product or
nonzero higher operation is a hypothesis. The conclusion rules out
trivialization in general, without asserting that spheres furnish examples.
-/

namespace OMA.S_mo_326944

structure Circle where
  c : ℝ
  s : ℝ
  unit : c ^ 2 + s ^ 2 = 1

abbrev Point := Circle × Circle × Circle

def central (p : Point) : Prop := p.1.c = 1 ∧ p.2.1.c = 1

def critical (p : Point) : Prop :=
  (central p ∧ p.2.2.c = 0 ∧ p.2.2.s = 0) ∨
  (¬ central p ∧ p.1.s * p.2.2.c = 0 ∧ p.2.1.s * p.2.2.c = 0 ∧ p.2.2.s = 0)

noncomputable def negCount (a : ℝ) : ℕ := if a < 0 then 1 else 0

noncomputable def index (p : Point) : ℕ :=
  negCount (p.1.c * p.2.2.c) + negCount (p.2.1.c * p.2.2.c) + negCount (-p.2.2.c)

def atIndex (n : ℕ) : Set Point := {p | critical p ∧ index p = n}

abbrev Forms := ℝ × ℝ × ℝ

def d (u : Forms) : Forms := (u.2.2, 0, 0)

def wedge (u v : Forms) : Forms :=
  (u.1 * v.2.1 - u.2.1 * v.1, u.1 * v.2.2 - u.2.2 * v.1,
    u.2.1 * v.2.2 - u.2.2 * v.2.1)

def obstruction : Prop :=
  ∀ (A B : Type) [Zero B] (f : A → Forms) (g : B → Forms)
    (m₂ : A → A → B) (m₃ : A → A → A → B)
    (U : A → A → Forms) (W : A → A → A → Forms),
    g 0 = 0 →
    (∀ v, d v = 0 → ∃ a, f a = v) →
    (∀ b v, g b = d v → b = 0) →
    (∀ a b, g (m₂ a b) + d (U a b) = wedge (f a) (f b)) →
    (∀ a b c, m₂ a b = 0 → m₂ b c = 0 →
      g (m₃ a b c) + d (W a b c) =
        wedge (f a) (U b c) + wedge (U a b) (f c)) →
    ∃ a b, m₃ a a b ≠ 0

theorem main :
    (∀ p, critical p → ¬central p ∧
      (p.1.c * p.2.2.c) * (p.2.1.c * p.2.2.c) * (-p.2.2.c) ≠ 0) ∧
    (atIndex 0).ncard = 1 ∧ (atIndex 1).ncard = 2 ∧
    (atIndex 2).ncard = 2 ∧ (atIndex 3).ncard = 1 ∧
    (∀ r s t : ℕ, (atIndex 0).ncard = 1 + r → (atIndex 1).ncard = 2 + r + s →
      (atIndex 2).ncard = 2 + s + t → r = 0 ∧ s = 0 ∧ t = 0) ∧
    obstruction := by
  sorry

end OMA.S_mo_326944
