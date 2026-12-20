import Mathlib

/-!
# Are the relations of being homeomorphic or being homotopy equivalent on the compact polyhedra definable in the structure of the natural numbers?

Source: https://mathoverflow.net/questions/446032
Credit: @chenyangsu

Question (Juan Atacama). Let `K(ℕ)` be the set of all finite simplicial complexes with vertices
in `ℕ`, and let `f : ℕ → K(ℕ)` be a computable bijection. Let `R` (resp. `S`) be the set of pairs
`(m, n)` of natural numbers such that the polyhedra `|f(m)|` and `|f(n)|` are homeomorphic
(resp. homotopy equivalent). Are the relations `R` and `S` definable in the structure `ℕ`?

Status. The question has no answers on MathOverflow (checked 2026-12-20). In the comments,
Zhen Lin and Wojowu expect the answer yes. For `S`, simplicial approximation shows that `S` is
recursively enumerable, hence definable. For `R`, a homeomorphism between polyhedra need not be
piecewise linear (Milnor's counterexample to the Hauptvermutung), so simplicial approximation
does not apply. We state the affirmative answer: both relations are definable. A disproof shows
that `R` or `S` is not definable.

Conventions.
* A finite simplicial complex with vertices in `ℕ` is a finite set `K` of nonempty finite
  subsets of `ℕ` (the simplices) that contains every nonempty subset of each of its simplices
  (`IsSimplicialComplex`). The empty complex is allowed. Its realization is empty.
* The geometric realization `|K|` (`realization K`) is the set of `x : ℕ → ℝ` with nonnegative
  coordinates such that, for some simplex `σ ∈ K`, `x` vanishes outside `σ` and the coordinates
  indexed by `σ` sum to `1`. This is the union of the closed geometric simplices spanned by the
  standard basis vectors `e i`, `i ∈ σ`, over the simplices `σ` of `K`. It carries the subspace
  topology of the product topology on `ℕ → ℝ`. Every point of `|K|` vanishes outside the finite
  vertex set `V` of `K`, and on functions vanishing outside `V` the product topology agrees with
  the Euclidean topology of `V → ℝ`. So `|K|` is the usual compact polyhedron of `K`.
* Homeomorphic means `Nonempty (|K| ≃ₜ |L|)`. Homotopy equivalent means
  `Nonempty (ContinuousMap.HomotopyEquiv |K| |L|)`, with Mathlib's homotopy equivalences.
* A map `f : ℕ → K(ℕ)` is computable when some computable `g : ℕ → List (List ℕ)` (Mathlib's
  `Computable`) lists the simplices of every `f n`, that is,
  `((g n).map List.toFinset).toFinset = f n`.
* The structure `ℕ` is `(ℕ, 0, 1, +, ·)`, in the first-order language `arith` defined below.
  A relation `T ⊆ ℕ × ℕ` is definable when `{v : Fin 2 → ℕ | (v 0, v 1) ∈ T}` is the solution
  set of a first-order formula without parameters (Mathlib's `Set.Definable ∅ arith`). Adding
  `<` or the successor function to the language, or allowing parameters, gives the same
  definable sets, because these are all definable from `0`, `1`, `+` and `·`.
* The question fixes one computable bijection `f`. Any two computable bijections differ by a
  computable permutation of `ℕ`, which is definable in `ℕ`, so the answer does not depend on
  `f`. The statement quantifies over all computable bijections. Such bijections exist, so the
  statement is not vacuous.
-/

namespace OMA.S_mo_446032

open FirstOrder FirstOrder.Language

/-- Function symbols of the language of arithmetic: the constants `0`, `1` and the binary
operations `+`, `·`. -/
inductive ArithFunc : ℕ → Type
  | zero : ArithFunc 0
  | one : ArithFunc 0
  | add : ArithFunc 2
  | mul : ArithFunc 2

/-- The first-order language of arithmetic `(0, 1, +, ·)`, with no relation symbols. -/
def arith : FirstOrder.Language :=
  { Functions := ArithFunc
    Relations := fun _ => Empty }

/-- The standard model `(ℕ, 0, 1, +, ·)` of the language of arithmetic. -/
instance : arith.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap := fun r => Empty.elim r

/-- `K` is a finite abstract simplicial complex with vertices in `ℕ`: every simplex is a
nonempty finite set of vertices, and every nonempty subset of a simplex is a simplex. -/
def IsSimplicialComplex (K : Finset (Finset ℕ)) : Prop :=
  ∀ σ ∈ K, σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ ∈ K

/-- The set `K(ℕ)` of all finite simplicial complexes with vertices in `ℕ`. -/
def FinSimplicialComplex : Type :=
  {K : Finset (Finset ℕ) // IsSimplicialComplex K}

/-- The geometric realization `|K| ⊆ ℕ → ℝ`: the union over the simplices `σ ∈ K` of the closed
simplex of nonnegative functions vanishing outside `σ` whose values on `σ` sum to `1`. It is
given the subspace topology of the product topology on `ℕ → ℝ`. -/
def realization (K : Finset (Finset ℕ)) : Set (ℕ → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∃ σ ∈ K, (∀ i ∉ σ, x i = 0) ∧ ∑ i ∈ σ, x i = 1}

/-- `f : ℕ → K(ℕ)` is computable: a computable function `g : ℕ → List (List ℕ)` lists the
simplices of each complex `f n`. -/
def IsComputableMap (f : ℕ → FinSimplicialComplex) : Prop :=
  ∃ g : ℕ → List (List ℕ), Computable g ∧
    ∀ n, ((g n).map List.toFinset).toFinset = (f n).1

/-- The relation `R`: the pairs `(m, n)`, written as `v : Fin 2 → ℕ` with `v 0 = m` and
`v 1 = n`, such that `|f m|` and `|f n|` are homeomorphic. -/
def homeomorphicRel (f : ℕ → FinSimplicialComplex) : Set (Fin 2 → ℕ) :=
  {v | Nonempty (realization (f (v 0)).1 ≃ₜ realization (f (v 1)).1)}

/-- The relation `S`: the pairs `(m, n)`, written as `v : Fin 2 → ℕ` with `v 0 = m` and
`v 1 = n`, such that `|f m|` and `|f n|` are homotopy equivalent. -/
def homotopyEquivRel (f : ℕ → FinSimplicialComplex) : Set (Fin 2 → ℕ) :=
  {v | Nonempty (ContinuousMap.HomotopyEquiv
    (realization (f (v 0)).1) (realization (f (v 1)).1))}

/-- For every computable bijection `f : ℕ → K(ℕ)`, the relations `R` (homeomorphism of the
polyhedra `|f m|`, `|f n|`) and `S` (homotopy equivalence) are both first-order definable in
the structure `(ℕ, 0, 1, +, ·)`. -/
theorem main : ∀ f : ℕ ≃ FinSimplicialComplex, IsComputableMap f →
    (∅ : Set ℕ).Definable arith (homeomorphicRel f) ∧
    (∅ : Set ℕ).Definable arith (homotopyEquivRel f) := by
  sorry

end OMA.S_mo_446032
