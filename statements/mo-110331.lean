import Mathlib

namespace OMA.S_mo_110331

namespace Cayley
abbrev Chain (I : Type) := I →₀ ℤ
abbrev Word (X : Type) := List (X × Bool)

structure Pres (G X R : Type) [Group G] where
  gen : X → G
  rel : R → Word X

variable {G X R : Type} [Group G] (P : Pres G X R)

def step (g : G) (a : X × Bool) : G :=
  if a.2 then g * P.gen a.1 else g * (P.gen a.1)⁻¹

def finish (g : G) (w : Word X) := w.foldl (step P) g

noncomputable def edge (g : G) (a : X × Bool) : Chain (G × X) :=
  if a.2 then Finsupp.single (g,a.1) 1 else -Finsupp.single (step P g a,a.1) 1

noncomputable def path (g : G) : Word X → Chain (G × X)
  | [] => 0
  | a :: w => edge P g a + path (step P g a) w

noncomputable def boundary : Chain (G × R) →+ Chain (G × X) :=
  Finsupp.liftAddHom (fun i => (smulAddHom ℤ _).flip (path P i.1 (P.rel i.2)))

def mass {I : Type} (c : Chain I) : ℕ := c.sum fun _ n => n.natAbs

/-- Derivations in the free group presentation. Only applications of
relators cost one unit. Congruence allows arbitrary word contexts. -/
inductive Deriv : Word X → Word X → ℕ → Prop
  | refl (w) : Deriv w w 0
  | cancel (x : X) (b : Bool) : Deriv [(x,b),(x,!b)] [] 0
  | cell (r : R) : Deriv (P.rel r) [] 1
  | symm {u v n} : Deriv u v n → Deriv v u n
  | trans {u v w n m} : Deriv u v n → Deriv v w m → Deriv u w (n+m)
  | cat {u v w z n m} : Deriv u v n → Deriv w z m → Deriv (u++w) (v++z) (n+m)

/-- Finite presentations (finite index types below), with hyperbolicity
expressed by a linear Dehn bound on null words. Together with soundness
and generation this also requires that these relations present G. -/
def Hyper : Prop :=
  (∀ g, ∃ w, finish P 1 w = g) ∧
  (∀ r, finish P 1 (P.rel r) = 1) ∧
  ∃ K : ℕ, ∀ w, finish P 1 w = 1 → ∃ n, Deriv P w [] n ∧ n ≤ K * w.length

def piTwo := {c | boundary P c = 0}

def strictC (k : ℝ) := {c | ∀ y ∈ piTwo P, (mass (c+y) : ℝ) > k * mass (boundary P c)}

def augmentedC (k : ℝ) := piTwo P ∪ strictC P k

/-- A group-ring scalar acts by a finite integral sum of left translates.
A single supported coefficient 1 gives the translation in the question. -/
noncomputable def ringAct (a : Chain G) (x : Chain (G × R)) : Chain (G × R) :=
  a.sum fun g n => n • Finsupp.mapDomain (fun i : G × R => (g*i.1,i.2)) x

/-- Evaluate expressions inside S. Since S need not be additive, each
binary sum must be admissible. We allow even a whole group-ring scalar
in one step whenever its result lies in S. No intermediate diagram
outside S may be used as an operand. -/
inductive Built (S : Set (Chain (G × R))) (F : Finset (Chain (G × R))) :
    Chain (G × R) → Prop
  | seed {x} : x ∈ F → x ∈ S → Built S F x
  | add {x y} : Built S F x → Built S F y → x+y ∈ S → Built S F (x+y)
  | act (a : Chain G) {x} : Built S F x → ringAct a x ∈ S → Built S F (ringAct a x)

def generated (S : Set (Chain (G × R))) : Prop :=
  ∃ F : Finset (Chain (G × R)), (↑F : Set _) ⊆ S ∧ ∀ x ∈ S, Built S F x

def stabilizes (C : ℝ → Set (Chain (G × R))) (T : Set (Chain (G × R))) :=
  ∃ n : ℝ, ∀ k > n, C k = T

end Cayley
open Cayley

theorem main :
    (¬ (∀ (G X R : Type) [Group G] [Finite X] [Finite R] (P : Pres G X R),
      Hyper P → ∀ k : ℝ, 0 < k → generated (strictC P k))) ∧
    (¬ (∀ (G X R : Type) [Group G] [Finite X] [Finite R] (P : Pres G X R),
      Hyper P → ∀ k : ℝ, 0 < k → generated (augmentedC P k))) ∧
    (∀ (G X R : Type) [Group G] [Finite X] [Finite R] (P : Pres G X R),
      Hyper P → ¬ stabilizes (strictC P) (piTwo P) ∧
        stabilizes (augmentedC P) (piTwo P)) := by sorry

end OMA.S_mo_110331
