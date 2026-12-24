import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto

/-!
# Self homotopy equivalences moving the first Pontryagin class
Source: https://mathoverflow.net/questions/364159/a-homotopy-equivalence-from-a-variety-to-itself-that-is-not-homotopic-to-a-homeo
Credit: @Cameron-Lyons

Yes. We give the witness in complete-intersection coordinates.
A list of odd degrees ≥ 3 specifies a smooth complete intersection
threefold in complex projective space of dimension 3 plus the list
length (take general equations). All are simply connected. We use
the odd-degree homotopy classification of Libgober and Wood, so the
homotopy type is specified by the product of the degrees and Euler
number. The three Newton sums below give the Euler number and the
coefficient of the first Pontryagin class in hyperplane coordinates.

We exhibit products with arbitrarily many factors in a single such
homotopy type. The maps in question permute the factors by homotopy
equivalences. We obstruct the entire homotopy class of each nonidentity
permutation. In the indicated bases an integral degree-two action A
has rows the images of the hyperplane generators. Fourth powers of
the generators vanish. Retain their (2,2) cross coefficients. By
Novikov every homeomorphism also preserves the rational first
Pontryagin class. Thus its action satisfies homeoConstraints.
A restriction from factor j to factor i that is a homotopy
equivalence induces a unit on H², so A i j has square one.

The conclusion is the explicit obstruction in these coordinates,
together with a construction of the actual product homotopy
equivalences for any realizations and the restriction calculation
for every map homotopic to one of them. The proof header details the
standard topological identifications used in this translation.
-/

namespace OMA.S_mo_364159

open Function Set ContinuousMap
open scoped Classical BigOperators Topology

noncomputable section

abbrev Multi := List ℕ

def oddDegrees (d : Multi) : Prop :=
  d ≠ [] ∧ ∀ k ∈ d, 3 ≤ k ∧ Odd k

def weight (r : ℕ) (d : Multi) : ℤ :=
  (d.map fun k => (k : ℤ)^r - 1).sum

def first (d : Multi) : ℤ := 4 - weight 1 d

def pontryagin (d : Multi) : ℤ := 4 - weight 2 d

/-- Six times the Euler characteristic. -/
def euler6 (d : Multi) : ℤ :=
  (d.prod : ℤ) * (first d ^ 3 - 3 * first d * pontryagin d + 2 * (4 - weight 3 d))

def sameType (d b : Multi) : Prop :=
  d.prod = b.prod ∧ euler6 d = euler6 b

abbrev Rows (n : ℕ) := Fin n → Fin n → ℤ

def action {n : ℕ} (A : Rows n) (v : Fin n → ℤ) (i : Fin n) :=
  ∑ j, A i j * v j

def fourth {n : ℕ} (A : Rows n) : Prop :=
  ∀ i j k, j ≠ k → 6 * A i j ^ 2 * A i k ^ 2 = 0

def homeoConstraints {n : ℕ} (D : Fin n → Multi) (A : Rows n) : Prop :=
  Bijective (action A) ∧ fourth A ∧
    ∀ j, (∑ i, pontryagin (D i) * A i j ^ 2) = pontryagin (D j)

def diagonalSigns {n : ℕ} (A : Rows n) : Prop :=
  (∀ i, A i i ^ 2 = 1) ∧ ∀ i j, i ≠ j → A i j = 0

section

variable {n : ℕ} (X : Fin n → Type) [∀ i, TopologicalSpace (X i)]

/-- Include the j-th factor at a fixed tuple of base points. -/
def axis (p : ∀ i, X i) (j : Fin n) : C(X j, ∀ i, X i) :=
  ⟨fun x => Function.update p j x,by
    apply continuous_pi
    intro k
    by_cases hk : k = j
    · subst k
      simp only [Function.update_self]
      exact continuous_id
    · simp only [Function.update_of_ne hk]
      exact continuous_const⟩

def slice (g : C((∀ i, X i), ∀ i, X i)) (p : ∀ i, X i) (i j : Fin n) : C(X j, X i) :=
  (ContinuousMap.eval i).comp (g.comp (axis X p j))

def compatible (g : C((∀ i, X i), ∀ i, X i)) (A : Rows n) : Prop :=
  ∀ (p : ∀ i, X i) i j (e : X j ≃ₕ X i),
    (slice X g p i j).Homotopic e.toFun → A i j ^ 2 = 1

end

def obstructed {n : ℕ} (D : Fin n → Multi) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ A : Rows n, (∀ i, A i (σ i) ^ 2 = 1) → ¬homeoConstraints D A) ∧
  ∀ (X : Fin n → Type) [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)]
    (e : ∀ i, X (σ i) ≃ₕ X i),
    ∃ F : (∀ i, X i) ≃ₕ (∀ i, X i), (∀ x i, F x i = e i (x (σ i))) ∧
      ∀ g, F.toFun.Homotopic g → ∀ A, compatible X g A → ¬homeoConstraints D A

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ D : Fin n → Multi,
      (∀ i, oddDegrees (D i)) ∧ (∀ i j, sameType (D i) (D j)) ∧
      Injective (fun i => pontryagin (D i)) ∧
      (∀ A, homeoConstraints D A ↔ diagonalSigns A) ∧
      (∃ σ, obstructed D σ) ∧
      (∀ σ, obstructed D σ ↔ σ ≠ Equiv.refl _) := by
  sorry

end

end OMA.S_mo_364159

