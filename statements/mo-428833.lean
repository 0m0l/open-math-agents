import Mathlib

/-!
# Local finiteness for nonproper actions and a five-type bound

Source: https://mathoverflow.net/questions/428833
Credit: @samuelkahessay

There are two different finiteness questions, and the special source
of the action in the question does matter.

For the motivating restrictions from Homeo₀(S¹) to PSL(2,ℝ) in
dimension three with no global fixed points, at most FIVE conjugacy
types of stabilizers occur. We use the following external input.
Chen and Mann, Structure theorems for actions of homeomorphism groups,
Theorem 2.14 and the proof of the orbit classification theorem in §3,
place any point stabilizer between the identity component of the
stabilizer of a finite configuration and its full setwise stabilizer.
The configuration has size at most three by the dimension bound and
is nonempty here. On the oriented circle the pointwise stabilizer is
connected, by interpolation on the complementary arcs. Intersecting
with PSL(2,ℝ) gives precisely the bounds in Supported below. The other
two inputs are elementary properties of the projective circle action:
it preserves cyclic order and acts transitively on cyclically ordered
triples, hence also on configurations of each smaller positive size.
The formal argument proves the five-type bound for any such action.

This does not make the individual orbits locally finite. Even taking
the circle action on one factor of a three-torus, with two passive
factors, rules that out. The individual-orbit assertion below holds
for any action on the first factor, in particular both groups above.

For general nonproper Lie actions, even local finiteness of stabilizer
types fails. Let the abelian cylinder S¹ × ℝ (multiply the first
coordinates and add the second ones) act on the three-torus below.
Stabilizer conjugacy is just equality. All orbits are compact circles,
the action is continuous, effective and has no fixed point, and each
stabilizer projects onto the whole real line, so it is not compact.
The failure of local finiteness occurs despite the simple orbit space.
-/

namespace OMA.S_mo_428833

open Set Topology
noncomputable section
universe u v w
variable {G : Type u} [Group G] {S : Type v} [MulAction G S]

def Fix (F : Finset S) (g : G) : Prop := ∀ a ∈ F, g • a = a

def Preserve (F : Finset S) (g : G) : Prop := ∀ a : S, g • a ∈ F ↔ a ∈ F

/-- A cyclic-order-preserving permutation of a finite configuration
which fixes one of its points fixes every point. -/
def CyclicOrderTest (G : Type u) [Group G] (S : Type v) [MulAction G S] : Prop :=
  ∀ (F : Finset S), F.card ≤ 3 → ∀ g : G, Preserve F g →
    ∀ a ∈ F, g • a = a → Fix F g

/-- A reference configuration in each size. For the boundary action of
PSL(2,ℝ) on the projective line, use cyclically ordered triples. -/
def SmallTransitive (G : Type u) [Group G] (S : Type v) [MulAction G S] : Prop :=
  ∃ std : ℕ → Finset S, ∀ F : Finset S, F.Nonempty → F.card ≤ 3 →
    ∃ t : G, ∀ a : S, t • a ∈ std F.card ↔ a ∈ F

/-- The conclusion of the configuration support theorem restricted
to the acting subgroup, in dimension at most three and without global
fixed points. -/
def Supported (G : Type u) [Group G] (S : Type v) [MulAction G S]
    (X : Type w) [MulAction G X] : Prop :=
  ∀ x : X, ∃ F : Finset S, F.Nonempty ∧ F.card ≤ 3 ∧
    (∀ g : G, Fix F g → g • x = x) ∧ (∀ g : G, g • x = x → Preserve F g)

abbrev Torus := Circle × Circle × Circle
abbrev Cylinder := Circle × ℝ

def turn (g : Cylinder) (x : Torus) : Torus :=
  (g.1 * Circle.exp (g.2 * (x.2.1 : ℂ).re) * x.1, x.2)

def stabilizer (x : Torus) : Set Cylinder := {g | turn g x = x}

def orbit (x : Torus) : Set Torus := range fun g => turn g x

/-- Local finiteness of the distinct values of a label. -/
def LocallyFew {A B : Type*} [TopologicalSpace A] (f : A → B) : Prop :=
  ∀ a, ∃ U : Set A, IsOpen U ∧ a ∈ U ∧ (f '' U).Finite

theorem main :
    (∀ (G : Type u) [Group G] (S : Type v) [MulAction G S] (X : Type w) [MulAction G X],
      CyclicOrderTest G S → SmallTransitive G S → Supported G S X →
      ∃ A : Fin 5 → Set G, ∀ x : X, ∃ (i : Fin 5) (t : G),
        ∀ g : G, g • x = x ↔ t*g*t⁻¹ ∈ A i) ∧
    (∀ (A : Type u) [Nonempty A] (act : A → Circle → Circle),
      ¬ LocallyFew (fun x : Torus => range fun g => (act g x.1, x.2))) ∧
    Continuous (fun t : Cylinder × Torus => turn t.1 t.2) ∧
    (∀ x, turn (1,0) x = x) ∧
    (∀ (a b : Cylinder) (x : Torus), turn (a.1*b.1,a.2+b.2) x = turn a (turn b x)) ∧
    (∀ a, (∀ x, turn a x = x) → a = (1,0)) ∧
    (∀ x, ∃ g, turn g x ≠ x) ∧
    (∀ x y, y ∈ orbit x ↔ y.2 = x.2) ∧
    (∀ (x : Torus) (s : ℝ), ∃ z : Circle, (z,s) ∈ stabilizer x) ∧
    ¬ LocallyFew stabilizer := by
  sorry

end
end OMA.S_mo_428833

