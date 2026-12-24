import Mathlib

/-!
# Strictness of the Hopkins–Weiler poset pattern avoidance inequality

Source: https://arxiv.org/abs/1208.5718v6 (Hopkins and Weiler, Pattern avoidance in poset
permutations, Section 5: the strictness expectation stated after Conjecture 7, page 11)

Let `P` be a poset on `n` elements. A permutation on `P` is a bijection `σ : {1, …, n} → P`,
read as the list `(σ₁, …, σₙ)`. For a permutation `π = π₁ ⋯ π_k` on a `k`-element poset `Q`
(a pattern), `σ` contains `π` if it has entries `σ_{i₁}, …, σ_{i_k}` with `i₁ < ⋯ < i_k` such that
for all `1 ≤ a < b ≤ k` the order relation (`<`, `>` or incomparable) between `σ_{i_a}` and
`σ_{i_b}` is the same as between `π_a` and `π_b`; otherwise `σ` avoids `π`. `Av_P(π)` is the
number of permutations on `P` that avoid `π`. The two patterns here are lists of the hill poset
`{1}, {2} ⊂ {1, 2}` (subsets ordered by containment):
- `{1}{1,2}{2}`: a hill (two incomparable elements strictly below a third) with its top in the
  middle;
- `{1}{2}{1,2}`: a hill with its top last.

Conjecture 7 of the paper asserts `Av_P({1}{1,2}{2}) ≤ Av_P({1}{2}{1,2})` for any poset `P`.
The authors then write: we expect strict inequality in Conjecture 7 if and only if `P` contains
either of `R₁` or `R₂` as an induced subposet, where the Hasse diagrams on page 11 show
- `R₁`: four elements `c, u, x, y` with `c < u < y` and `x < y` (and `x` incomparable to `c` and
  `u`);
- `R₂`: the zigzag on five elements `u, x, c, y, v` whose only strict comparisons are `u < y`,
  `x < y`, `x < v` and `c < v`.
Computer tests on all posets with at most seven elements support this. The statement below is
this expectation: `Av_P({1}{1,2}{2}) < Av_P({1}{2}{1,2})` holds exactly when `P` contains `R₁`
or `R₂` as an induced subposet.

Conventions:
- A finite poset is a type `P` with `[Fintype P] [PartialOrder P]`, in any universe; the empty
  poset is allowed (both counts are then `1` and neither `R₁` nor `R₂` occurs).
- A permutation on `P` is an equivalence `w : Fin (Fintype.card P) ≃ P`; positions are `0`-indexed
  (`Fin n` instead of `{1, …, n}`), which changes nothing since only their order is used.
- Incomparability is Mathlib's `IncompRel (· ≤ ·) a b`, that is `¬ a ≤ b ∧ ¬ b ≤ a`; `<` is the
  strict order of `P`. Entries at different positions are distinct, so for each of the three
  pairs of entries the relation is one of `<`, `>`, incomparable, and `OccursA` / `OccursB`
  prescribe it for all three pairs exactly as the containment definition does for the patterns
  `{1}{1,2}{2}` and `{1}{2}{1,2}`.
- `avA P` and `avB P` count the avoiding permutations with `Nat.card` of a subtype of the finite
  type `Fin (Fintype.card P) ≃ P`, so no junk value arises.
- Containing `R₁` (resp. `R₂`) as an induced subposet is expressed by exhibiting elements of `P`
  with exactly the comparabilities of `R₁` (resp. `R₂`): every pair of the exhibited elements is
  either strictly comparable as in the diagram or incomparable (for `R₁`, `c < y` follows from
  `c < u < y`), so the elements are distinct and the induced subposet on them is isomorphic to
  `R₁` (resp. `R₂`); conversely an induced copy yields such elements. This is the same as the
  existence of an order embedding `R₁ ↪o P` (resp. `R₂ ↪o P`).
- Strict inequality in Conjecture 7 is read as `avA P < avB P`; the statement is the
  biconditional alone and neither assumes nor includes the weak inequality `avA P ≤ avB P`.

Not stated here: Conjecture 7 itself (the weak inequality, stated separately as `mo-212683` and
reportedly proved later by William Deng), the refinement over fixed sets of left-to-right minima
suggested by the authors' computer tests, and the discussion of the patterns `{1}{1,2}{3}` and
`{1}{3}{1,2}`.

Credit: @cenyejinxi
-/

namespace OMA.S_hopkins_weiler_strict_avoidance

/-- An occurrence of the pattern `{1}{1,2}{2}` in `w` at positions `i < j < k`: a hill with its
top in the middle, i.e. `w i < w j`, `w k < w j`, and `w i`, `w k` incomparable. -/
def OccursA {P : Type*} [PartialOrder P] {n : ℕ} (w : Fin n ≃ P) (i j k : Fin n) : Prop :=
  i < j ∧ j < k ∧ w i < w j ∧ w k < w j ∧ IncompRel (· ≤ ·) (w i) (w k)

/-- An occurrence of the pattern `{1}{2}{1,2}` in `w` at positions `i < j < k`: a hill with its
top last, i.e. `w i < w k`, `w j < w k`, and `w i`, `w j` incomparable. -/
def OccursB {P : Type*} [PartialOrder P] {n : ℕ} (w : Fin n ≃ P) (i j k : Fin n) : Prop :=
  i < j ∧ j < k ∧ w i < w k ∧ w j < w k ∧ IncompRel (· ≤ ·) (w i) (w j)

/-- `Av_P({1}{1,2}{2})`: the number of permutations on `P` avoiding `{1}{1,2}{2}`. -/
noncomputable def avA (P : Type*) [Fintype P] [PartialOrder P] : ℕ :=
  Nat.card {w : Fin (Fintype.card P) ≃ P // ∀ i j k, ¬ OccursA w i j k}

/-- `Av_P({1}{2}{1,2})`: the number of permutations on `P` avoiding `{1}{2}{1,2}`. -/
noncomputable def avB (P : Type*) [Fintype P] [PartialOrder P] : ℕ :=
  Nat.card {w : Fin (Fintype.card P) ≃ P // ∀ i j k, ¬ OccursB w i j k}

/-- `P` contains `R₁` as an induced subposet: elements `c, u, x, y` with `c < u < y`, `x < y`,
and `x` incomparable to `c` and to `u`. -/
def ContainsR1 (P : Type*) [PartialOrder P] : Prop :=
  ∃ c u x y : P, c < u ∧ u < y ∧ x < y ∧ IncompRel (· ≤ ·) c x ∧ IncompRel (· ≤ ·) u x

/-- `P` contains `R₂` as an induced subposet: elements `u, x, c, y, v` with `u < y`, `x < y`,
`x < v`, `c < v`, and the remaining six pairs incomparable. -/
def ContainsR2 (P : Type*) [PartialOrder P] : Prop :=
  ∃ u x c y v : P, u < y ∧ x < y ∧ x < v ∧ c < v ∧
    IncompRel (· ≤ ·) u x ∧ IncompRel (· ≤ ·) u c ∧ IncompRel (· ≤ ·) x c ∧
    IncompRel (· ≤ ·) u v ∧ IncompRel (· ≤ ·) c y ∧ IncompRel (· ≤ ·) y v

theorem main : ∀ (P : Type*) [Fintype P] [PartialOrder P],
    (avA P < avB P ↔ ContainsR1 P ∨ ContainsR2 P) := by
  sorry

end OMA.S_hopkins_weiler_strict_avoidance
