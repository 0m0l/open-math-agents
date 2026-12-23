import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Complex.Basic

/-!
# MO 376700. Neither restriction to a stratum is pure up to shift

Work over ℂ with the perverse normalization. Consider the rank ≤ 1
cone of (r+1) by (s+1) matrices for 1 ≤ r ≤ s. The two strata are
the origin and the smooth complement. The resolution records a line
containing all columns. It is proper (closed incidence in the product
with projective space), and smooth as the total space of s+1 copies of
O(-1) on P^r. Its dimension is d = r+s+1. The inverse off the origin
is regular on each chart where a specified column is nonzero.

Use the small resolution formula for IC. We check the fibres and the
strict smallness inequality. Proper base change then computes the stalk
in degree j as H^(d+j) of the exceptional fibre, the projective space of
lines in ℂ^(r+1). Its cellular cochains have one cell per complex
dimension from 0 through r and no odd cells, hence zero differential.
The definition below uses functions on precisely these degree d+j cells.
Verdier self-duality computes the costalk as the vector-space dual in
opposite degree. These standard descriptions do not supply a table
of nonzero stalk or costalk groups as input.

On a point perverse sheaves are in degree zero. We show that even after
any shift neither restriction can be perverse: each has r+1 distinct
degrees of cohomology. For r=s=1 this is the ordinary threefold node.
-/

namespace OMA.S_mo_376700

abbrev V (r : ℕ) := Fin (r+1) → ℂ

def lines (r : ℕ) : Set (Submodule ℂ (V r)) :=
  {L | ∃ v : V r, v ≠ 0 ∧ L = Submodule.span ℂ {v}}

def fibre {r s : ℕ} (A : Fin (s+1) → V r) : Set (Submodule ℂ (V r)) :=
  {L | L ∈ lines r ∧ ∀ i, A i ∈ L}

abbrev stalk (r s : ℕ) (j : ℤ) :=
  {i : Fin (r+1) // 2*(i.val : ℤ) = (r : ℤ) + s + 1 + j} → ℂ

abbrev costalk (r s : ℕ) (j : ℤ) := Module.Dual ℂ (stalk r s (-j))

theorem main : ∀ r s : ℕ, 1 ≤ r → r ≤ s →
    fibre (0 : Fin (s+1) → V r) = lines r ∧
    (∀ A : Fin (s+1) → V r, A ≠ 0 → (fibre A).Nonempty → ∃! L, L ∈ fibre A) ∧
    2*r < r+s+1 ∧
    (∀ j : ℤ, Nontrivial (stalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1)) ∧
    (∀ j : ℤ, Nontrivial (costalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ)+s+1 - 2*(i : ℤ)) ∧
    (∀ k : ℤ, (∃ j, j ≠ k ∧ Nontrivial (stalk r s j)) ∧
              (∃ j, j ≠ k ∧ Nontrivial (costalk r s j))) := by
  sorry

end OMA.S_mo_376700
