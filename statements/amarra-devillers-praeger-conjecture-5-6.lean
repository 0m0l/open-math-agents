import Mathlib

/-!
# Amarra–Devillers–Praeger automorphism conjecture for rectangular designs

Source: https://arxiv.org/abs/2607.03029 (Conjecture 5.6, inside Remark 5.5 (d) of v1, the only
revision; definitions from Section 2, Construction 5.1 and Remarks 5.2, 5.3, 5.7)

A block design, or `1`-design, `D̃ = (P̃, B̃)` is a finite set `P̃` of points together with a
collection `B̃` of subsets of `P̃` (the blocks) such that, for some constants `k̃ ≥ 2` and
`r̃ ≥ 1`, every block has size `k̃` and every point lies in exactly `r̃` blocks (Section 2).

Construction 5.1. Let `D̃ = (P̃, B̃)` be a `1`-design with block size `k̃ ≥ 2`. Let `e₁, e₂ > 1`
be integers such that `e₁ - 1` divides `e₂ - 1`, let `Δᵢ = {1, …, eᵢ}` for `i = 1, 2`,
`Δ = Δ₁ × Δ₂`, `m = (e₂ - 1) / (e₁ - 1)` and `P = P̃ × Δ`. For each `(i, j) ∈ Δ`, a subset
`B ⊆ P` lies in `ℬ_(i,j)` if and only if there is an `m`-to-`1` function
`Φ : Δ₂ ∖ {j} → Δ₁ ∖ {i}` such that
* `B ∩ (P̃ × {(i,j)}) = B̃₀ × {(i,j)}` for some `B̃₀ ∈ B̃`,
* `|B ∩ (P̃ × {(x,j)})| = 1` if `x ≠ i`,
* `|B ∩ (P̃ × {(x,y)})| = 1` if `x ≠ i`, `y ≠ j` and `Φ(y) = x`, and
* `B ∩ (P̃ × {(x,y)}) = ∅` otherwise.
Then `D(D̃, (e₁, e₂)) = (P, ℬ)` with `ℬ = ⋃_{(i,j) ∈ Δ} ℬ_(i,j)`.

`Aut` of a design is the group of permutations of its points mapping its set of blocks onto
itself. Remark 5.2 notes `Aut(D̃) ≀ (S_{e₁} × S_{e₂}) ≤ Aut(D(D̃, (e₁, e₂)))`. The wreath product
acts on `P̃ × (Δ₁ × Δ₂)` by independent automorphisms of `D̃` in the cells `P̃ × {(x,y)}`
together with arbitrary permutations of the rows `Δ₁` and of the columns `Δ₂`: on the set of
cells it induces `S_{e₁} × S_{e₂}` acting on `Δ₁ × Δ₂`, and the stabiliser of a cell induces
`Aut(D̃)` on it (Remark 5.7).

Conjecture 5.6. If `e₁ ≥ 3`, then `Aut(D(D̃, (e₁, e₂))) = Aut(D̃) ≀ (S_{e₁} × S_{e₂})`.

Conventions:
- The conjecture is read with its implicit quantifiers: for every `1`-design `D̃` as in
  Construction 5.1 and all integers `e₁ ≥ 3`, `e₂ ≥ 2` with `e₁ - 1 ∣ e₂ - 1`.
- `P̃` is an arbitrary finite type `α`; the blocks of `D̃` form a set `Bt : Finset (Finset α)`
  (no repeated blocks; the problem page says a set of `k̃`-subsets). `IsOneDesign Bt` is the
  definition of Section 2, with `k̃ ≥ 2` and `r̃ ≥ 1`. The page omits `r̃ ≥ 1`, but the paper
  assumes it, and without it the conjecture fails trivially: with no blocks on a nonempty point
  set, `D` has no blocks and `Aut(D)` is all of `Sym(P)`. The empty point type is allowed; then
  both groups are trivial.
- `Δ₁ = Fin e₁` and `Δ₂ = Fin e₂` (labels `0, …, eᵢ - 1` instead of `1, …, eᵢ`), and
  `P = α × Fin e₁ × Fin e₂`; the point `(p, x, y)` lies in the cell `P̃ × {(x,y)}`.
- `cellTrace B x y` is the set of `p` with `(p, x, y) ∈ B`, so that
  `B ∩ (P̃ × {(x,y)}) = cellTrace B x y × {(x,y)}`; the four conditions of Construction 5.1
  become: the trace at `(i,j)` is a block of `D̃`; the trace at `(x,j)`, `x ≠ i`, has one element;
  the trace at `(Φ y, y)`, `y ≠ j`, has one element; the trace at every other cell is empty.
  The other cells are the `(x,y)` with `y ≠ j` and `x ≠ Φ y` (this includes row `i`, as `Φ`
  takes values in `Δ₁ ∖ {i}`).
- `Φ` is a function between the subtypes `{y // y ≠ j}` and `{x // x ≠ i}`; `m`-to-`1` means
  that every element of the codomain has exactly `m` preimages (as in Remark 5.3 of the
  source). `m = (e₂ - 1) / (e₁ - 1)` in `ℕ`, which is exact under the hypotheses.
- `designAut ℬ` is the set of permutations `π` of the points with `{π(B) | B ∈ ℬ} = ℬ`; it is
  used both for `Aut(D̃)` (with `ℬ = B̃`) and for `Aut(D(D̃, (e₁, e₂)))`.
- `wreathAut Bt e₁ e₂` is the wreath product in the action described above: the permutations
  `(p, x, y) ↦ (g x y p, σ x, τ y)` with every `g x y ∈ Aut(D̃)`, `σ ∈ Sym(Fin e₁)` and
  `τ ∈ Sym(Fin e₂)`. The conjectured equality is equality of these two sets of permutations
  of `P` (equality of permutation groups on `P`, not an abstract isomorphism); it contains the
  inclusion of Remark 5.2.

Credit: @cenyejinxi
-/

namespace OMA.S_amarra_devillers_praeger_conjecture_5_6

/-- The automorphisms of an incidence structure with point type `P` and set of blocks `ℬ`:
the permutations of the points mapping the set of blocks onto itself. -/
def designAut {P : Type*} [DecidableEq P] (ℬ : Set (Finset P)) : Set (Equiv.Perm P) :=
  {π | (fun B : Finset P => B.image π) '' ℬ = ℬ}

/-- `(α, Bt)` is a `1`-design (block design) in the sense of the source: for some `k ≥ 2` and
`r ≥ 1`, every block has size `k` and every point lies in exactly `r` blocks. -/
def IsOneDesign {α : Type*} [Fintype α] [DecidableEq α] (Bt : Finset (Finset α)) : Prop :=
  (∃ k : ℕ, 2 ≤ k ∧ ∀ b ∈ Bt, b.card = k) ∧
    ∃ r : ℕ, 1 ≤ r ∧ ∀ p : α, (Bt.filter (fun b => p ∈ b)).card = r

/-- The trace of `B ⊆ α × Fin e₁ × Fin e₂` on the cell `α × {(x,y)}`, as a subset of `α`. -/
def cellTrace {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (B : Finset (α × Fin e1 × Fin e2)) (x : Fin e1) (y : Fin e2) : Finset α :=
  Finset.univ.filter (fun p => (p, x, y) ∈ B)

/-- `Φ` is `m`-to-`1`: every element of the codomain has exactly `m` preimages. -/
def IsMToOne {X Y : Type*} [Fintype X] [DecidableEq Y] (m : ℕ) (Φ : X → Y) : Prop :=
  ∀ y : Y, (Finset.univ.filter (fun x => Φ x = y)).card = m

/-- The block family `ℬ_(i,j)` of Construction 5.1, with `m = (e₂ - 1) / (e₁ - 1)`. -/
def blocksAt {α : Type*} [Fintype α] [DecidableEq α] (Bt : Finset (Finset α)) (e1 e2 : ℕ)
    (i : Fin e1) (j : Fin e2) : Set (Finset (α × Fin e1 × Fin e2)) :=
  {B | ∃ Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i},
    IsMToOne ((e2 - 1) / (e1 - 1)) Φ ∧
    cellTrace B i j ∈ Bt ∧
    (∀ x : Fin e1, x ≠ i → (cellTrace B x j).card = 1) ∧
    (∀ y : {y : Fin e2 // y ≠ j}, (cellTrace B (Φ y).1 y.1).card = 1) ∧
    (∀ y : {y : Fin e2 // y ≠ j}, ∀ x : Fin e1, x ≠ (Φ y).1 → cellTrace B x y.1 = ∅)}

/-- The set of blocks `ℬ = ⋃_{(i,j)} ℬ_(i,j)` of `D(D̃, (e₁, e₂))`. -/
def blocks {α : Type*} [Fintype α] [DecidableEq α] (Bt : Finset (Finset α)) (e1 e2 : ℕ) :
    Set (Finset (α × Fin e1 × Fin e2)) :=
  ⋃ i : Fin e1, ⋃ j : Fin e2, blocksAt Bt e1 e2 i j

/-- The wreath product `Aut(D̃) ≀ (S_{e₁} × S_{e₂})` acting on `α × Fin e₁ × Fin e₂`: an
automorphism of `D̃` in each cell, together with a permutation of the rows and a permutation
of the columns. -/
def wreathAut {α : Type*} [Fintype α] [DecidableEq α] (Bt : Finset (Finset α)) (e1 e2 : ℕ) :
    Set (Equiv.Perm (α × Fin e1 × Fin e2)) :=
  {π | ∃ (σ : Equiv.Perm (Fin e1)) (τ : Equiv.Perm (Fin e2)) (g : Fin e1 → Fin e2 → Equiv.Perm α),
    (∀ x y, g x y ∈ designAut (Bt : Set (Finset α))) ∧
    ∀ p x y, π (p, x, y) = (g x y p, σ x, τ y)}

theorem main :
    ∀ (α : Type*) [Fintype α] [DecidableEq α] (Bt : Finset (Finset α)), IsOneDesign Bt →
      ∀ e1 e2 : ℕ, 3 ≤ e1 → 2 ≤ e2 → (e1 - 1) ∣ (e2 - 1) →
        designAut (blocks Bt e1 e2) = wreathAut Bt e1 e2 := by
  sorry

end OMA.S_amarra_devillers_praeger_conjecture_5_6
