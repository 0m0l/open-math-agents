import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Discrete
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.ZMod

/-!
# E-infinity cochains of finite two-complexes by free pro-p diagrams
Source: https://mathoverflow.net/questions/491768/e-infinity-structures-on-cochain-complexes-of-2-complexes
Credit: @Cameron-Lyons

The question leaves the coefficients open. Fix a prime p. For a finite
connected CW complex of dimension ≤ 2 the following data determine
its E-infinity cochains over the prime field, up to quasi-isomorphism:
Euler characteristic and the pro-p completion of the fundamental group.
Equivalently use the set of finite p-group quotients with the Euler
characteristic. No nilpotence assumption on the fundamental group.

Here is the concrete diagram model in which to prove sufficiency.
Collapse a maximal tree and adjoin cancelling generator-relator pairs
to compare presentations with the same numbers r,m of generators
and relators (possible exactly at equal Euler characteristic).
Use two copies of the rank r free pro-p group F and a common source
D free of rank r+m, mapping identically on the first r generators,
and sending the last m to 1 on one side, to the relators on the other.
Apply continuous mod-p cochains of classifying spaces and take the
homotopy pullback. The proof header details why this computes ordinary
E-infinity cochains. In particular isomorphism already at the level
of the two maps is stronger than equivalence of the resulting algebras.

The paired map onto the fiber product over the presented pro-p group
is encoded by presents below. The theorem classifies these diagrams
up to actual continuous isomorphism, even requiring the same change
on the two copies of F. It works for all groups with the indicated
free basis, residual finiteness and Frattini quotient properties.
Also checked is the induced isomorphism on the actual cosimplicial
algebra of continuous mod-p functions on the bar double mapping
cylinder, including pointwise operations and every simplicial index
map. Normalization carries the usual functorial E-infinity structure.
-/

namespace OMA.S_mo_491768

open Set Function LinearMap
open scoped Classical

noncomputable section

abbrev Coord (p n : ℕ) := Fin n → ZMod p

variable {p r m : ℕ} {A F D G H : Type}

/-- Concrete group properties used for the free groups. The first
two clauses give topological generation and substitution of words,
the third gives finite separation, and the rest express that the elementary
abelian quotient is functorial for substitutions and detects generation. -/
def frame (p n : ℕ) (A : Type) [Group A] [TopologicalSpace A] :=
  ∃ (a : Fin n → A) (w : A → Coord p n),
    Dense (Subgroup.closure (Set.range a) : Set A) ∧
    (∀ b : Fin n → A, ∃ f : A →* A, Continuous f ∧ ∀ i, f (a i) = b i) ∧
    (∀ x y : A, x ≠ y → ∃ (B : Type) (_ : Group B) (_ : Finite B)
      (_ : TopologicalSpace B) (_ : T2Space B) (h : A →* B), Continuous h ∧ h x ≠ h y) ∧
    (∀ x y, w (x*y) = w x + w y) ∧
    (∀ v, ∃ x ∈ Subgroup.closure (Set.range a), w x = v) ∧
    (∀ f : A →* A, Continuous f → ∀ x y, w x = w y → w (f x) = w (f y)) ∧
    ∀ S : Subgroup A, IsClosed (S : Set A) → (∀ v, ∃ x ∈ S, w x = v) → S = ⊤

variable [Group F] [Group D] [Group G] [Group H]
  [TopologicalSpace F] [TopologicalSpace D] [TopologicalSpace G] [TopologicalSpace H]

def presents (u v : D →* F) (q : F →* G) :=
  Continuous u ∧ Continuous v ∧ Continuous q ∧ Surjective q ∧
  ∀ x y, q x = q y ↔ ∃ z, u z = x ∧ v z = y

def iso (f : G →* H) : Prop := Continuous f ∧ Bijective f

def sameDiagram (u v u' v' : D →* F) :=
  ∃ (s : F →* F) (t : D →* D), iso s ∧ iso t ∧
    (∀ z, u' (t z) = s (u z)) ∧ (∀ z, v' (t z) = s (v z))

/-- Homogeneous continuous bar cochains on a profinite group. -/
abbrev Bar (p k : ℕ) (A : Type) := (Fin (k+1) → A) → ZMod p

def admissible [Group A] [TopologicalSpace A] {k : ℕ} (c : Bar p k A) :=
  Continuous c ∧ ∀ a : A, ∀ x, c (fun i => a * x i) = c x

/-- The interval in simplicial degree k. -/
abbrev Times (k : ℕ) := Fin (k+1) →o Fin 2

def endpoint (k : ℕ) (i : Fin 2) : Times k := ⟨fun _ => i,monotone_const⟩

abbrev Raw (p k : ℕ) (F D : Type) :=
  Bar p k F × Bar p k F × (Times k → Bar p k D)

/-- Functions on both ends and on the cylinder, agreeing at the seams. -/
def cochains (p k : ℕ) (u v : D →* F) : Set (Raw p k F D) :=
  {c | admissible c.1 ∧ admissible c.2.1 ∧ (∀ i, admissible (c.2.2 i)) ∧
    (∀ x, c.2.2 (endpoint k 0) x = c.1 (u ∘ x)) ∧
    (∀ x, c.2.2 (endpoint k 1) x = c.2.1 (v ∘ x))}

def pull {k : ℕ} (s : F →* F) (t : D →* D) (c : Raw p k F D) : Raw p k F D :=
  (fun x => c.1 (s ∘ x), fun x => c.2.1 (s ∘ x), fun i x => c.2.2 i (t ∘ x))

def op {j k : ℕ} (a : Fin (j+1) →o Fin (k+1)) (c : Raw p j F D) : Raw p k F D :=
  (fun x => c.1 (x ∘ a), fun x => c.2.1 (x ∘ a), fun i x => c.2.2 (i.comp a) (x ∘ a))

/-- Isomorphism of the whole cosimplicial algebra by substitution. -/
def cochainEquiv (p : ℕ) (u v u' v' : D →* F) :=
  ∃ (s : F →* F) (t : D →* D), ∀ k : ℕ,
    Set.BijOn (pull s t) (cochains p k u' v') (cochains p k u v) ∧
    (∀ c d : Raw p k F D, pull s t (c+d) = pull s t c + pull s t d ∧
      pull s t (c*d) = pull s t c * pull s t d) ∧
    pull s t (1 : Raw p k F D) = 1 ∧
    ∀ j : ℕ, ∀ a : Fin (j+1) →o Fin (k+1),
      MapsTo (op a) (cochains p j u v) (cochains p k u v) ∧
      MapsTo (op a) (cochains p j u' v') (cochains p k u' v') ∧
      ∀ c : Raw p j F D, pull s t (op a c) = op a (pull s t c)

theorem main :
    ∀ [Fact p.Prime] [CompactSpace F] [T2Space F] [CompactSpace D] [T2Space D]
    [T2Space G] [T2Space H]
    (hf : frame p r F) (hd : frame p (r+m) D)
    (u v u' v' : D →* F) (q : F →* G) (q' : F →* H),
    presents u v q → presents u' v' q' →
    ((∃ e : G →* H, iso e) ↔ sameDiagram u v u' v' ∧ cochainEquiv p u v u' v') := by
  sorry

end

end OMA.S_mo_491768

