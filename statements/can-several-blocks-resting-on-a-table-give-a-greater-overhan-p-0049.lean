import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Can several blocks resting on a table give a greater overhang than one?

Source: https://lefttosolve.com/physics/p/can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049
Posed by Aolong Zha, Qianwei Zhuang, and Qiong Chang (Nov 2026), arXiv:2611.37113 §7;
building on Paterson–Zwick (arXiv:0707.0093) and Paterson–Peres–Thorup–Winkler–Zwick (arXiv:0710.2357).

For each integer `N ≥ 1`, consider a two-dimensional frictionless stack of `N` rigid, homogeneous,
horizontal rectangular blocks of unit length and unit weight resting on the semi-infinite table
`(-∞, 0]` at height `0`. Block `i` has centre abscissa `x_i`, horizontal interval
`I_i = [x_i - 1/2, x_i + 1/2]`, and integer layer `ℓ_i ∈ {1, ..., N}`; blocks in the same layer
have disjoint interiors. Vertical compressive contact forces `F_{ij} ≥ 0` act between adjacent
layers (`ℓ_i = ℓ_j + 1`) at contact abscissae `p_{ij} ∈ I_i ∩ I_j` (with `I_0 = (-∞, 0]`, `ℓ_0 = 0`
for the table), satisfying vertical force balance and moment balance about `x = 0` on every block.

Let `D(N)` be the supremum of the overhang `max_i (x_i + 1/2)` over all balanced `N`-block stacks,
and let `D_1(N)` be the supremum over balanced `N`-block stacks having exactly one block in the
bottom layer (`ℓ_i = 1`).

Theorem (`main`): `D(N) = D_1(N)` for every integer `N ≥ 1`.
-/

namespace OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049

open scoped BigOperators

/-- A planar placement of `N` unit-length horizontal blocks: block `i` has centre abscissa `x i`
and integer layer `layer i`. -/
structure Stack (N : ℕ) where
  x : Fin N → ℝ
  layer : Fin N → ℕ

/-- The layer index of a support: `0` for the table (`none`), and `layer j` for block `j`. -/
def supportLayer {N : ℕ} (layer : Fin N → ℕ) : Option (Fin N) → ℕ
  | none => 0
  | some j => layer j

/-- The closed horizontal interval of a support: `(-∞, 0]` for the table (`none`), and
`[x j - 1/2, x j + 1/2]` for block `j`. -/
def supportInterval {N : ℕ} (x : Fin N → ℝ) : Option (Fin N) → Set ℝ
  | none => Set.Iic 0
  | some j => Set.Icc (x j - 1 / 2) (x j + 1 / 2)

/-- Geometric validity of an `N`-block stack: every block lies in a layer `1 ≤ ℓ_i ≤ N`, and
distinct blocks in the same layer have disjoint interiors (`|x_i - x_j| ≥ 1`). -/
def IsValidPlacement {N : ℕ} (s : Stack N) : Prop :=
  (∀ i : Fin N, 1 ≤ s.layer i ∧ s.layer i ≤ N) ∧
  (∀ i j : Fin N, i ≠ j → s.layer i = s.layer j → (1 : ℝ) ≤ |s.x i - s.x j|)

/-- A stack is balanced if it is geometrically valid and admits nonnegative compressive vertical
contact forces `F i j` acting at abscissae `p i j ∈ I_i ∩ I_j` between adjacent layers
(`ℓ_i = ℓ_j + 1`) satisfying vertical force balance and moment balance about the table edge `0`
for every block `i`. -/
def IsBalanced {N : ℕ} (s : Stack N) : Prop :=
  IsValidPlacement s ∧
  ∃ (F : Fin N → Option (Fin N) → ℝ) (p : Fin N → Option (Fin N) → ℝ),
    (∀ i : Fin N, ∀ j : Option (Fin N), 0 ≤ F i j) ∧
    (∀ i : Fin N, ∀ j : Option (Fin N), F i j ≠ 0 →
      s.layer i = supportLayer s.layer j + 1 ∧
      p i j ∈ supportInterval s.x (some i) ∧
      p i j ∈ supportInterval s.x j) ∧
    (∀ i : Fin N,
      ∑ j : Option (Fin N), F i j = 1 + ∑ k : Fin N, F k (some i)) ∧
    (∀ i : Fin N,
      ∑ j : Option (Fin N), F i j * p i j = s.x i + ∑ k : Fin N, F k (some i) * p k (some i))

/-- A stack has a single base block if exactly one block lies in the bottom layer (`ℓ_i = 1`). -/
def HasSingleBase {N : ℕ} (s : Stack N) : Prop :=
  ∃! i : Fin N, s.layer i = 1

/-- The overhang `max_i (x_i + 1/2)` of a nonempty `N`-block stack. -/
noncomputable def overhang {N : ℕ} (hN : 0 < N) (s : Stack N) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i : Fin N => s.x i + 1 / 2)

/-- Supremum `D(N)` of the overhang over all balanced `N`-block stacks. -/
noncomputable def D (N : ℕ) (hN : 0 < N) : ℝ :=
  sSup { d : ℝ | ∃ s : Stack N, IsBalanced s ∧ d = overhang hN s }

/-- Supremum `D_1(N)` of the overhang over all balanced `N`-block stacks with exactly one block
in the bottom layer. -/
noncomputable def D1 (N : ℕ) (hN : 0 < N) : ℝ :=
  sSup { d : ℝ | ∃ s : Stack N, IsBalanced s ∧ HasSingleBase s ∧ d = overhang hN s }

/-- **Main Theorem.** For every integer `N ≥ 1`, allowing multiple blocks in the bottom layer
gives no strictly greater supremum overhang than restricting to a single bottom-layer block:
`D(N) = D_1(N)`. -/
theorem main :
    ∀ (N : ℕ) (hN : 0 < N), D N hN = D1 N hN := by
  sorry

end OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
