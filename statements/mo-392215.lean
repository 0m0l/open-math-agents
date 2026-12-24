import Mathlib

/-!
# Smooth Complete 2D Toric Fans Containing the Standard Cone (Resolution of Singularities)

Source: https://mathoverflow.net/q/392215
Location: Comment [3] (second comment by Piotr Achinger, P.S.):
"P.S. I now noticed that you want X to be smooth. Then the above applies, but now we want every
cone of the fan spanned by a basis of ℤ². In dimension two, this means a sequence of vectors
(0, 1) = v₀, v₁, ..., v_m = (1, 0) with increasing slope, not all contained in a half-space, and
such that every pair (v_{i-1}, vᵢ) spans ℤ². There is plenty of those (take any S as above and
apply toric resolution of singularities which in this case will mean continued fractions
expansions of rational numbers are finite)."

Statement:
Define `det (u w : ℤ × ℤ) := u.1 * w.2 - u.2 * w.1` and call `u : ℤ × ℤ` primitive if
`Nat.gcd u.1.natAbs u.2.natAbs = 1`.
1. **Unimodular basis characterization:** Two vectors `u w : ℤ × ℤ` span `ℤ × ℤ` as a `ℤ`-module
   if and only if `det u w = 1 ∨ det u w = -1` (in particular, `det u w = 1` implies `{u, w}` is
   a `ℤ`-basis of `ℤ²`).
2. **Smooth 2D toric cone resolution:** For every pair of primitive vectors `u w : ℤ × ℤ` with
   `0 < det u w`, there exists a list `vs : List (ℤ × ℤ)` starting with `u`, ending with `w`,
   of length `≥ 2`, such that:
   - every vector in `vs` is primitive and lies in the closed positive cone spanned by `u` and `w`
     (i.e. `0 ≤ det u v` and `0 ≤ det v w`);
   - every consecutive pair `(a, b)` in `vs` satisfies `det a b = 1` (hence spans `ℤ²`).
3. **Complete smooth fan refinement:** For any list `S : List (ℤ × ℤ)` of primitive vectors with
   `S.head? = some (0, 1)`, `S.getLast? = some (1, 0)`, and every consecutive pair `(a, b)` in `S`
   satisfying `0 < det a b`, there exists a smooth refinement `R : List (ℤ × ℤ)` containing every
   element of `S` (so `∀ s ∈ S, s ∈ R`), starting with `(0, 1)`, ending with `(1, 0)`, with every
   vector primitive and every consecutive pair satisfying `det a b = 1` (plus `det (1, 0) (0, 1) = 1`
   closing the standard cone `[0, ∞)²`).
4. **Infinitely many examples not contained in any closed half-space:** There exists an explicit
   family `F : ℕ → List (ℤ × ℤ)` of smooth complete 2D fans containing `(0, 1)` and `(1, 0)` such
   that for every `k : ℕ`:
   - `F k` starts with `(0, 1)`, ends with `(1, 0)`, and every consecutive pair has `det = 1`
     (and `det (1, 0) (0, 1) = 1`);
   - the rays of `F k` are not contained in any closed half-space of `ℝ²`
     (`∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∃ v ∈ F k, a * (v.1 : ℝ) + b * (v.2 : ℝ) < 0`);
   - for `j ≠ k`, the underlying sets of rays `{v | v ∈ F j}` and `{v | v ∈ F k}` are distinct.

What is not formalized:
The equivalence between smooth complete fans in `ℝⁿ` and smooth compact complex toric
varieties (a textbook theorem of toric geometry), and the higher-dimensional classification
(`n ≥ 3`). This formalizes the complete lattice-fan combinatorics and 2D smooth toric resolution
theorem from Piotr Achinger's P.S. comment [3].

Credit: @yhay81
-/

namespace OMA.S_mo_392215

theorem main :
    let det : ℤ × ℤ → ℤ × ℤ → ℤ := fun u w => u.1 * w.2 - u.2 * w.1
    let prim : ℤ × ℤ → Prop := fun u => Nat.gcd u.1.natAbs u.2.natAbs = 1
    -- 1. Unimodular basis characterization
    (∀ u w : ℤ × ℤ,
      (∀ z : ℤ × ℤ, ∃ a b : ℤ, a • u + b • w = z) ↔ det u w = 1 ∨ det u w = -1) ∧
    -- 2. Smooth 2D toric cone resolution
    (∀ u w : ℤ × ℤ, prim u → prim w → 0 < det u w →
      ∃ vs : List (ℤ × ℤ),
        vs.head? = some u ∧
        vs.getLast? = some w ∧
        2 ≤ vs.length ∧
        (∀ v ∈ vs, prim v ∧ 0 ≤ det u v ∧ 0 ≤ det v w) ∧
        vs.IsChain (fun a b => det a b = 1)) ∧
    -- 3. Complete smooth fan refinement preserving all rays of S
    (∀ S : List (ℤ × ℤ),
      S.head? = some (0, 1) →
      S.getLast? = some (1, 0) →
      (∀ s ∈ S, prim s) →
      S.IsChain (fun a b => 0 < det a b) →
      ∃ R : List (ℤ × ℤ),
        R.head? = some (0, 1) ∧
        R.getLast? = some (1, 0) ∧
        (∀ s ∈ S, s ∈ R) ∧
        (∀ v ∈ R, prim v) ∧
        R.IsChain (fun a b => det a b = 1) ∧
        det (1, 0) (0, 1) = 1) ∧
    -- 4. Infinitely many distinct smooth complete 2D fans containing the standard cone
    (∃ F : ℕ → List (ℤ × ℤ),
      (∀ k : ℕ,
        (F k).head? = some (0, 1) ∧
        (F k).getLast? = some (1, 0) ∧
        (∀ v ∈ F k, prim v) ∧
        (F k).IsChain (fun a b => det a b = 1) ∧
        det (1, 0) (0, 1) = 1 ∧
        (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
          ∃ v ∈ F k, a * (v.1 : ℝ) + b * (v.2 : ℝ) < 0)) ∧
      (∀ j k : ℕ, j ≠ k → {v | v ∈ F j} ≠ {v | v ∈ F k})) := by
  sorry

end OMA.S_mo_392215
