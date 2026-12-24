import Mathlib

/-!
# Unique Combinatorial Normal Forms for Labeled 1-Trusses

Source: https://arxiv.org/abs/2208.13758
Christoph Dorn and Christopher L. Douglas, *Manifold diagrams and tame tangles* (`mdiag.tex`),
Section 2 (`altdefn` `term:truss-coarsening`, `defn:normal-forms`, `cor:normalization`, and
`obs` `rmk:normal-forms-for-gen-labelled-trusses`).

What is stated:
We formalize combinatorial 1-truss coarsenings and unique normal forms for both closed and open
`C`-labeled 1-trusses (for any label type `C : Type`):
1. (Closed 1-trusses.) A closed 1-truss of width `m : ℕ` has `2 * m + 1` cells indexed by
   `Fin (2 * m + 1)`, where even indices are singular (`0`-cells, including endpoints `0` and
   `2 * m`) and odd indices are regular (`1`-cells). A `C`-labeling is a map
   `f : Fin (2 * m + 1) → C`. A coarsening `φ : IsClosedCoarsening m f m' f'` is a monotone
   surjective map `φ : Fin (2 * m + 1) → Fin (2 * m' + 1)` preserving labels
   (`∀ j, f' (φ j) = f j`), endpoints (`φ 0 = 0`, `φ (last) = last`), and regular cells
   (`∀ j, j.1 % 2 = 1 → (φ j).1 % 2 = 1`).
   Define `IsClosedNormalized m f` as the property that every closed coarsening from `(m, f)`
   has `m' = m` (and hence `φ = id`).
   We prove:
   - (Singular-preimage rigidity.) Every even cell `2 * k` has a unique preimage under `φ`,
     which is even (`2 * i`), and every coarsening with `m' = m` is the identity
     (`∀ j, (φ j).1 = j.1`).
   - (Local characterization of normal forms.) `IsClosedNormalized m f` holds iff for every
     interior singular index `0 < i < m`, `¬ (f (2 * i - 1) = f (2 * i) ∧ f (2 * i) = f (2 * i + 1))`.
   - (Existence and uniqueness of normal form, `cor:normalization` &
     `rmk:normal-forms-for-gen-labelled-trusses`.) Every `C`-labeled closed 1-truss `(m, f)`
     admits a unique normalized labeled closed 1-truss `(m', f')` together with a unique
     coarsening `φ : Fin (2 * m + 1) → Fin (2 * m' + 1)` from `(m, f)` to `(m', f')`.
2. (Open 1-trusses.) An open 1-truss of width `m : ℕ` has `2 * m + 1` cells where even indices
   are regular (`1`-cells, including endpoints) and odd indices are singular (`0`-cells). A
   coarsening `φ : IsOpenCoarsening m f m' f'` is a monotone surjective label-preserving map
   sending even cells to even cells (which automatically preserves endpoints).
   We prove the exact analogue:
   - Every coarsening with `m' = m` is the identity.
   - `IsOpenNormalized m f` holds iff for every singular index `i < m`,
     `¬ (f (2 * i) = f (2 * i + 1) ∧ f (2 * i + 1) = f (2 * i + 2))`.
   - Every `C`-labeled open 1-truss `(m, f)` admits a unique normalized labeled open 1-truss
     `(m', f')` and a unique coarsening `φ` from `(m, f)` to `(m', f')`.

Not stated:
- Higher-dimensional `n`-truss bundles (`n ≥ 2`), topological meshes, stratified homeomorphisms,
  framed PL structures, manifold diagrams, and classification of stable tangle singularities.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2208_13758

def IsClosedCoarsening {C : Type} (m : ℕ) (f : Fin (2 * m + 1) → C)
    (m' : ℕ) (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)) : Prop :=
  Monotone φ ∧
  Function.Surjective φ ∧
  (∀ j, f' (φ j) = f j) ∧
  (φ ⟨0, Nat.zero_lt_succ _⟩).1 = 0 ∧
  (φ ⟨2 * m, by omega⟩).1 = 2 * m' ∧
  (∀ j, j.1 % 2 = 1 → (φ j).1 % 2 = 1)

def IsClosedNormalized {C : Type} (m : ℕ) (f : Fin (2 * m + 1) → C) : Prop :=
  ∀ (m' : ℕ) (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)),
    IsClosedCoarsening m f m' f' φ → m' = m

def IsOpenCoarsening {C : Type} (m : ℕ) (f : Fin (2 * m + 1) → C)
    (m' : ℕ) (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)) : Prop :=
  Monotone φ ∧
  Function.Surjective φ ∧
  (∀ j, f' (φ j) = f j) ∧
  (∀ j, j.1 % 2 = 0 → (φ j).1 % 2 = 0)

def IsOpenNormalized {C : Type} (m : ℕ) (f : Fin (2 * m + 1) → C) : Prop :=
  ∀ (m' : ℕ) (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)),
    IsOpenCoarsening m f m' f' φ → m' = m

def MainClaim : Prop :=
  (∀ (C : Type) (m : ℕ) (f : Fin (2 * m + 1) → C),
    (∀ (m' : ℕ) (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)),
      IsClosedCoarsening m f m' f' φ →
      (∀ k : Fin (m' + 1), ∃! i : Fin (m + 1), (φ ⟨2 * i.1, by omega⟩).1 = 2 * k.1) ∧
      (m' = m → ∀ j : Fin (2 * m + 1), (φ j).1 = j.1)) ∧
    (IsClosedNormalized m f ↔
      ∀ i : ℕ, (h0 : 0 < i) → (hi : i < m) →
        ¬ (f ⟨2 * i - 1, by omega⟩ = f ⟨2 * i, by omega⟩ ∧
           f ⟨2 * i, by omega⟩ = f ⟨2 * i + 1, by omega⟩)) ∧
    (∃ (m' : ℕ) (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)),
      IsClosedCoarsening m f m' f' φ ∧
      IsClosedNormalized m' f' ∧
      (∀ (m'' : ℕ) (f'' : Fin (2 * m'' + 1) → C) (ψ : Fin (2 * m + 1) → Fin (2 * m'' + 1)),
        IsClosedCoarsening m f m'' f'' ψ →
        IsClosedNormalized m'' f'' →
        ∃ he : m'' = m',
          (∀ j : Fin (2 * m + 1), (ψ j).1 = (φ j).1) ∧
          (∀ j : Fin (2 * m' + 1), f'' ⟨j.1, by omega⟩ = f' j)))) ∧
  (∀ (C : Type) (m : ℕ) (f : Fin (2 * m + 1) → C),
    (∀ (m' : ℕ) (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)),
      IsOpenCoarsening m f m' f' φ →
      (φ ⟨0, Nat.zero_lt_succ _⟩).1 = 0 ∧
      (φ ⟨2 * m, by omega⟩).1 = 2 * m' ∧
      (m' = m → ∀ j : Fin (2 * m + 1), (φ j).1 = j.1)) ∧
    (IsOpenNormalized m f ↔
      ∀ i : ℕ, (hi : i < m) →
        ¬ (f ⟨2 * i, by omega⟩ = f ⟨2 * i + 1, by omega⟩ ∧
           f ⟨2 * i + 1, by omega⟩ = f ⟨2 * i + 2, by omega⟩)) ∧
    (∃ (m' : ℕ) (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)),
      IsOpenCoarsening m f m' f' φ ∧
      IsOpenNormalized m' f' ∧
      (∀ (m'' : ℕ) (f'' : Fin (2 * m'' + 1) → C) (ψ : Fin (2 * m + 1) → Fin (2 * m'' + 1)),
        IsOpenCoarsening m f m'' f'' ψ →
        IsOpenNormalized m'' f'' →
        ∃ he : m'' = m',
          (∀ j : Fin (2 * m + 1), (ψ j).1 = (φ j).1) ∧
          (∀ j : Fin (2 * m' + 1), f'' ⟨j.1, by omega⟩ = f' j))))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2208_13758
