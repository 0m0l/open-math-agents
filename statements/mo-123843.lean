import Mathlib

/-!
# Generalized pure braid groups acting on trees with free or abelian stabilizers

Source: https://mathoverflow.net/questions/123843

Question: Consider the generalized pure braid groups (pure Artin groups) `PBH_3`, `PBH_4`, and
`PBD_n` (`n ≥ 4`), each defined as the kernel of the natural homomorphism `B(W) → W` from the
Artin group `B(W)` of the finite Coxeter group `W` onto `W`. Unlike fiber-type pure braid groups,
do these groups have a nontrivial generalized free product structure, i.e., do they act on trees
with easier stabilizers such as free groups or abelian groups?

Formalization notes:
- For any Coxeter matrix `m : I → I → ℕ`, `ArtinGroup m` is the presented group with braid
  relations `altWord a_i a_j (m i j) = altWord a_j a_i (m i j)` for `i ≠ j`, `CoxeterGroup m`
  adds `a_i^2 = 1`, and `PureArtinGroup m` is `ker (artinToCoxeter m)`.
- `coxeterH3`, `coxeterH4`, and `coxeterD n` give the standard Coxeter matrices of types `H_3`,
  `H_4`, and `D_n`.
- An action of `G` on a tree `T : SimpleGraph V` is a group action `MulAction G V` preserving
  adjacency (edge inversions are permitted).
- `main` states the affirmative disjunction: either `PBH_3` acts on a tree with free or abelian
  vertex stabilizers, or `PBH_4` acts without a global fixed vertex on a tree with free or abelian
  pointwise edge stabilizers, or some `PBD_n` (`n ≥ 4`) does so. Disproving `main` simultaneously
  rules out all three cases.
-/

namespace OMA.S_mo_123843

/-- Alternating word `a * b * a * ...` of length `k` in `FreeGroup I`. -/
def altWord {I : Type*} (a b : FreeGroup I) : ℕ → FreeGroup I
  | 0 => 1
  | k + 1 => a * altWord b a k

/-- Braid (Artin) relations associated to a Coxeter matrix `m : I → I → ℕ`. -/
def artinRels {I : Type*} (m : I → I → ℕ) : Set (FreeGroup I) :=
  { r | ∃ i j : I, i ≠ j ∧
      r = altWord (FreeGroup.of i) (FreeGroup.of j) (m i j) *
        (altWord (FreeGroup.of j) (FreeGroup.of i) (m i j))⁻¹ }

/-- Coxeter relations: the Artin relations together with `a_i^2 = 1`. -/
def coxeterRels {I : Type*} (m : I → I → ℕ) : Set (FreeGroup I) :=
  artinRels m ∪ { r | ∃ i : I, r = FreeGroup.of i * FreeGroup.of i }

/-- The Artin (generalized braid) group associated to a Coxeter matrix `m`. -/
abbrev ArtinGroup {I : Type*} (m : I → I → ℕ) : Type _ :=
  PresentedGroup (artinRels m)

/-- The Coxeter group associated to a Coxeter matrix `m`. -/
abbrev CoxeterGroup {I : Type*} (m : I → I → ℕ) : Type _ :=
  PresentedGroup (coxeterRels m)

/-- The natural quotient homomorphism from `ArtinGroup m` to `CoxeterGroup m`. -/
def artinToCoxeter {I : Type*} (m : I → I → ℕ) : ArtinGroup m →* CoxeterGroup m :=
  QuotientGroup.lift (Subgroup.normalClosure (artinRels m))
    (QuotientGroup.mk' (Subgroup.normalClosure (coxeterRels m)))
    (fun _ hx => (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.normalClosure_mono Set.subset_union_left hx))

/-- The pure Artin (generalized pure braid) group `ker (ArtinGroup m → CoxeterGroup m)`. -/
abbrev PureArtinGroup {I : Type*} (m : I → I → ℕ) : Type _ :=
  (artinToCoxeter m).ker

/-- Coxeter matrix of type `H_3`: `0 -3- 1 -5- 2`. -/
def coxeterH3 (i j : Fin 3) : ℕ :=
  if i = j then 1
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 3
  else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 5
  else 2

/-- Coxeter matrix of type `H_4`: `0 -5- 1 -3- 2 -3- 3`. -/
def coxeterH4 (i j : Fin 4) : ℕ :=
  if i = j then 1
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 5
  else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 3
  else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 3
  else 2

/-- Coxeter matrix of type `D_n`: chain `0 - 1 - ... - (n-2)` with `(n-1)` attached to `(n-3)`. -/
def coxeterD (n : ℕ) (i j : Fin n) : ℕ :=
  if i = j then 1
  else if (i.val + 1 = j.val ∧ j.val + 1 < n) ∨ (j.val + 1 = i.val ∧ i.val + 1 < n) then 3
  else if (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) then 3
  else 2

/-- Generalized pure braid group `PBH_3`. -/
abbrev PBH3 : Type := PureArtinGroup coxeterH3

/-- Generalized pure braid group `PBH_4`. -/
abbrev PBH4 : Type := PureArtinGroup coxeterH4

/-- Generalized pure braid group `PBD_n`. -/
abbrev PBD (n : ℕ) : Type := PureArtinGroup (coxeterD n)

/-- A group `H` is free if it is isomorphic to `FreeGroup α` for some basis type `α`. -/
def IsFreeGroup (H : Type) [Group H] : Prop :=
  ∃ α : Type, Nonempty (H ≃* FreeGroup α)

/-- A group `H` is abelian if all pairs of elements commute. -/
def IsAbelianGroup (H : Type) [Group H] : Prop :=
  ∀ a b : H, a * b = b * a

/-- A group action of `G` on a tree `T` by graph automorphisms. -/
def IsTreeAction (G : Type) [Group G] (V : Type) (T : SimpleGraph V) [MulAction G V] : Prop :=
  T.IsTree ∧ ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v)

/-- `G` admits an action on a tree whose vertex stabilizers are each free or abelian. -/
def HasFreeOrAbelianVertexStabs (G : Type) [Group G] : Prop :=
  ∃ (V : Type) (T : SimpleGraph V) (_ : MulAction G V),
    IsTreeAction G V T ∧
      ∀ v : V,
        IsFreeGroup (MulAction.stabilizer G v) ∨ IsAbelianGroup (MulAction.stabilizer G v)

/-- `G` admits a nontrivial action (no global fixed vertex) on a tree whose pointwise edge
stabilizers are each free or abelian. -/
def HasNontrivialFreeOrAbelianEdgeStabs (G : Type) [Group G] : Prop :=
  ∃ (V : Type) (T : SimpleGraph V) (_ : MulAction G V),
    IsTreeAction G V T ∧
      (¬ ∃ v : V, ∀ g : G, g • v = v) ∧
      ∀ u v : V, T.Adj u v →
        IsFreeGroup (↥(MulAction.stabilizer G u ⊓ MulAction.stabilizer G v)) ∨
          IsAbelianGroup (↥(MulAction.stabilizer G u ⊓ MulAction.stabilizer G v))

/-- Affirmative reading of MO 123843: either `PBH_3` acts on a tree with free or abelian vertex
stabilizers, or `PBH_4` or some `PBD_n` (`n ≥ 4`) acts without a global fixed vertex on a tree
with free or abelian pointwise edge stabilizers. -/
theorem main :
    HasFreeOrAbelianVertexStabs PBH3 ∨
      HasNontrivialFreeOrAbelianEdgeStabs PBH4 ∨
      ∃ n : ℕ, 4 ≤ n ∧ HasNontrivialFreeOrAbelianEdgeStabs (PBD n) := by
  sorry

end OMA.S_mo_123843
