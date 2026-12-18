/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Non-Archimedean Quasi-Split Gindikin–Karpelevich Formula (`mo-408626`)

Formalization of MathOverflow problem `mo-408626` (*Gindikin–Karpelevich formula in the
quasi-split case*):
Is there an analogue of Langlands's (1971) split $p$-adic Gindikin–Karpelevich formula for
quasi-split reductive groups over non-archimedean local fields?

The answer is **yes**, established by Casselman (1980, Theorem 3.1) and Lai (1980). By the
rank-1 reduction along a reduced expression in the relative Weyl group, the intertwining
scalar on the spherical vector factors over positive reduced relative roots `α ∈ Σ⁺_red` into
rank-1 unipotent integrals of exactly two types:

1. **Type `A₁` (`2α ∉ Σ`, `SL₂(E_α)` with residue cardinality `q`)**:
   The unipotent ball volume is `q^m`, and for `|X| < 1` the shell series converges to
   `(1 - X / q) / (1 - X)`.
2. **Type `²A₂` (`2α ∈ Σ`, unramified quasi-split `SU₃(E/F)` with residue cardinalities
   `q` and `q²`)**:
   The unipotent radical is the Heisenberg group `{(u, v) ∈ E² | Nm(u) + Tr(v) = 0}`, whose
   valuation-filtration ball volumes are `q^(2m)` for even `m` and `q^(2m - 1)` for odd `m`
   (reflecting the finite-field Heisenberg step counts `q³` on even steps and `q` on odd steps).
   For `|X| < 1`, the shell series converges to
   `((1 - X / q²) / (1 - X)) * ((1 + X / q) / (1 + X))`.
3. **General product formula**:
   For any finite collection of rank-1 factors (of type `A₁` or `²A₂`) with `q_i > 0` and
   `|X_i| < 1`, the product of the rank-1 unipotent integrals equals the closed-form
   Casselman–Gindikin–Karpelevich product.
-/

namespace OMA.S_mo_408626

/-- Valuation-shell Haar volume for a rank-1 split unipotent radical (`SL₂(E_α)` with residue
cardinality `q`): `1` for `m = 0` and `q^m - q^(m - 1)` for `m ≥ 1`. -/
def splitShellVol (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => q ^ (m + 1) - q ^ m

/-- Valuation-ball Haar volume for the rank-1 unramified quasi-split Heisenberg unipotent
radical (`SU₃(E/F)` with base residue cardinality `q`): `q^(2m)` for even `m` and
`q^(2m - 1)` for odd `m`. -/
def su3BallVol (q : ℝ) (m : ℕ) : ℝ :=
  q ^ (2 * m - m % 2)

/-- Valuation-shell Haar volume for the rank-1 unramified quasi-split `SU₃(E/F)` unipotent
radical. -/
def su3ShellVol (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => su3BallVol q (m + 1) - su3BallVol q m

/-- The two rank-1 unramified quasi-split root types over a non-archimedean local field:
`A₁` (`2α ∉ Σ`, `SL₂`) and `²A₂` (`2α ∈ Σ`, `SU₃`). -/
inductive RootType : Type
  | splitA1
  | quasiSplit2A2

/-- Data of a single rank-1 relative root factor: root type, residue cardinality `q`, and
Satake parameter `X`. -/
structure RootFactor : Type where
  kind : RootType
  q : ℝ
  X : ℝ

/-- The `m`-th shell summand of the unipotent intertwining integral for a rank-1 factor. -/
noncomputable def rootShellTerm (f : RootFactor) (m : ℕ) : ℝ :=
  match f.kind with
  | RootType.splitA1 => splitShellVol f.q m * (f.X / f.q) ^ m
  | RootType.quasiSplit2A2 => su3ShellVol f.q m * (f.X / f.q ^ 2) ^ m

/-- The closed-form Casselman–Gindikin–Karpelevich factor for a rank-1 relative root. -/
noncomputable def gkFactor (f : RootFactor) : ℝ :=
  match f.kind with
  | RootType.splitA1 => (1 - f.X / f.q) / (1 - f.X)
  | RootType.quasiSplit2A2 =>
      ((1 - f.X / f.q ^ 2) / (1 - f.X)) * ((1 + f.X / f.q) / (1 + f.X))

/-- Non-archimedean quasi-split Gindikin–Karpelevich formula (Casselman 1980, Lai 1980):
1. Rank-1 split (`A₁`) unipotent integral equals `(1 - X / q) / (1 - X)` for `q > 0`, `|X| < 1`;
2. Rank-1 quasi-split (`²A₂`, `SU₃`) unipotent integral equals
   `((1 - X / q²) / (1 - X)) * ((1 + X / q) / (1 + X))` for `q > 0`, `|X| < 1`;
3. Finite-field Heisenberg step count: for any finite additive groups `K, k`, surjective
   trace `Tr : K →+ k`, and norm `Nm : K → k`, `|{(u, v) ∈ K² | Nm u + Tr v = 0}| * |k| = |K|²`
   (yielding `q³` when `|K| = q²` and `|k| = q`);
4. General product formula: over any finite set of positive reduced relative roots of a
   quasi-split reductive group with `q_i > 0` and `|X_i| < 1`, the product of the rank-1
   unipotent integrals equals `∏ i, gkFactor (spec i)`. -/
theorem main :
    (∀ (q X : ℝ), 0 < q → |X| < 1 →
      HasSum (fun m => splitShellVol q m * (X / q) ^ m) ((1 - X / q) / (1 - X))) ∧
    (∀ (q X : ℝ), 0 < q → |X| < 1 →
      HasSum (fun m => su3ShellVol q m * (X / q ^ 2) ^ m)
        (((1 - X / q ^ 2) / (1 - X)) * ((1 + X / q) / (1 + X)))) ∧
    (∀ (K k : Type) [AddCommGroup K] [AddCommGroup k] [Fintype K] [Fintype k]
      [DecidableEq k] (Tr : K →+ k) (Nm : K → k),
      Function.Surjective Tr →
      Fintype.card { p : K × K // Nm p.1 + Tr p.2 = 0 } * Fintype.card k =
        Fintype.card K * Fintype.card K) ∧
    (∀ (ι : Type) [Fintype ι] (spec : ι → RootFactor),
      (∀ i, 0 < (spec i).q ∧ |(spec i).X| < 1) →
      (∏ i : ι, ∑' m : ℕ, rootShellTerm (spec i) m) = ∏ i : ι, gkFactor (spec i)) := by
  sorry

end OMA.S_mo_408626
